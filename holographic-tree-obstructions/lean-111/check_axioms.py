"""Check the output of `lake env lean Audit.lean`: every audited declaration may depend
only on the three standard axioms, and the required declarations must be among them."""
import re, sys
text = open(sys.argv[1], encoding="utf-8").read()
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = [l.strip() for l in open("audit_required.txt", encoding="utf-8") if l.strip()]
reports = {n: {a.strip() for a in v.split(",") if a.strip()}
           for n, v in re.findall(r"'(Ray111\.[^']+)' depends on axioms: \[([^\]]*)\]", text, re.S)}
for n in re.findall(r"'(Ray111\.[^']+)' does not depend on any axioms", text):
    reports[n] = set()
bad = {n: sorted(a - PERMITTED) for n, a in reports.items() if a - PERMITTED}
missing = [m for m in REQUIRED if m not in reports]
assert not missing, f"missing from audit output: {missing}"
assert not bad, f"non-standard axioms: {bad}"
assert "sorryAx" not in text
print(f"{len(reports)} declarations audited; all within {sorted(PERMITTED)}")
