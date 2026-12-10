"""Check the source digests, compile each module, replay it in the kernel and audit named theorems."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_axioms(transcript, names):
    records = re.findall(r"'([^\s]+)' depends on axioms:\s*\[([^\]]*)\]", transcript)
    records += [(name, "") for name in re.findall(r"'([^\s]+)' does not depend on any axioms", transcript)]
    if sorted(name for name, _ in records) != sorted(names):
        raise ValueError("Incomplete transitive axiom output")
    for name, axioms in records:
        if set(filter(None, map(str.strip, axioms.split(",")))) - STANDARD_AXIOMS:
            raise ValueError(f"Unexpected axiom for {name}: {axioms}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory-only", action="store_true", help="Check packaged source digests without compiling.")
    args = parser.parse_args()
    sources = []
    for line in (ROOT / "sources.sha256").read_text().splitlines():
        digest, name = line.split()
        path = ROOT / name
        if path.parent != ROOT or path.suffix != ".lean" or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Incorrect proof source: {name}")
        sources.append(path)
    names = (ROOT / "theorems.txt").read_text().splitlines()
    if len(set(sources)) != 111 or len(sources) != 111 or len(set(names)) != 832 or len(names) != 832:
        raise ValueError("Incomplete or duplicate proof inventory")
    print(f"Verified {len(sources)} proof sources and {len(names)} theorem names", flush=True)
    if args.inventory_only:
        return
    deps = os.environ.get("LEAN_PATH")
    if not deps:
        parser.error("Run inside the pinned Lake environment (lake env python3 ...)")
    with tempfile.TemporaryDirectory(prefix="treelabs-replay-") as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + deps)
        def run(*cmd):
            result = subprocess.run(cmd, cwd=work, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            if result.returncode:
                print(result.stdout, flush=True)
                result.check_returncode()
            return result.stdout
        for source in sources:
            shutil.copyfile(source, work / source.name)
            run("lean", "-DwarningAsError=true", "-o", source.stem + ".olean", source.name)
            output = run("leanchecker", "-v", source.stem)
            if f"replaying {source.stem}" not in output.splitlines():
                raise ValueError(f"Missing kernel replay: {source.stem}")
            print(f"Built and replayed {source.stem}", flush=True)
        audit = "".join(f"import {src.stem}\n" for src in sources)
        audit += "".join(f"#print axioms {name}\n" for name in names)
        (work / "PortfolioAxiomAudit.lean").write_text(audit)
        transcript = run("lean", "-DwarningAsError=true", "PortfolioAxiomAudit.lean")
        check_axioms(transcript, names)
        print(transcript, end="")
        print(f"PASS: {len(sources)} source modules replayed; {len(names)} transitive axiom reports checked")


if __name__ == "__main__":
    main()
