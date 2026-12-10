"""Check the output of `lake env lean Audit.lean`: every audited declaration may depend
only on the three standard axioms, and the headline theorem must be among them."""
import re, sys
text = open(sys.argv[1], encoding="utf-8").read()
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
MAIN = "Shirai.ising_triangle_magnetization"
reports = {n: {a.strip() for a in v.split(",") if a.strip()}
           for n, v in re.findall(r"'(Shirai\.[^']+)' depends on axioms: \[([^\]]*)\]", text)}
for n in re.findall(r"'(Shirai\.[^']+)' does not depend on any axioms", text):
    reports[n] = set()
bad = {n: sorted(a - PERMITTED) for n, a in reports.items() if a - PERMITTED}
assert MAIN in reports, f"{MAIN} missing from audit output"
assert not bad, f"non-standard axioms: {bad}"
assert "sorryAx" not in text
print(f"{len(reports)} declarations audited; all within {sorted(PERMITTED)}")
print(f"{MAIN}: {sorted(reports[MAIN])}")
