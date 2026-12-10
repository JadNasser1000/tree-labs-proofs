"""Every audited declaration may depend only on propext, Classical.choice and Quot.sound,
and the endpoint theorems must appear."""
import re, sys
text = open(sys.argv[1], encoding="utf-8").read()
allowed = {"propext", "Classical.choice", "Quot.sound"}
rep = {n: {a.strip() for a in v.split(",") if a.strip()}
       for n, v in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S)}
for n in re.findall(r"'([^']+)' does not depend on any axioms", text):
    rep[n] = set()
need = ["Spriet.equation11", "Spriet.Compact12.equation12_explicit",
        "Spriet.Compact12.equation12_sufficient", "Spriet.noWindow_kdReal_eq_zero",
        "Spriet.fourierPlancherel_integral",
        "Spriet.Compact12.equation12_explicit_iff",
        "Spriet.Compact12.incomparable_obstructs_equation12",
        "Spriet.Converse.Grid.all_prime_separators",
        "Spriet.Converse.Klein.klein_block_certificate"]
missing = [n for n in need if n not in rep]
bad = {n: sorted(a - allowed) for n, a in rep.items() if a - allowed}
assert not missing, missing
assert not bad, bad
assert "sorryAx" not in text
for n in need:
    print(n, sorted(rep[n]))
print("PASS")
