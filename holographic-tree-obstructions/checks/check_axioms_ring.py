"""Check the output of `lake env lean Audit.lean` for the ring project: every audited
declaration may depend only on the three standard axioms, and the headline theorems must
be among them."""
import re, sys
text = open(sys.argv[1], encoding="utf-8").read()
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = ["RingObs.no_tree_ring", "RingObs.cycle_profile", "RingObs.cycle_profile_seven",
            "RingObs.cycG_not_isTree", "RingObs.no_tree_ray207", "RingObs.row207_covers",
            "RingObs.S207N_eq_row207", "RingObs.S207N_compl", "RingObs.six_label_ring_tree"]
reports = {n: {a.strip() for a in v.split(",") if a.strip()}
           for n, v in re.findall(r"'(RingObs\.[^']+)' depends on axioms: \[([^\]]*)\]", text)}
for n in re.findall(r"'(RingObs\.[^']+)' does not depend on any axioms", text):
    reports[n] = set()
bad = {n: sorted(a - PERMITTED) for n, a in reports.items() if a - PERMITTED}
for name in REQUIRED:
    assert name in reports, f"{name} missing from audit output"
assert not bad, f"non-standard axioms: {bad}"
assert "sorryAx" not in text
print(f"{len(reports)} declarations audited; all within {sorted(PERMITTED)}")
for name in REQUIRED:
    print(f"{name}: {sorted(reports[name])}")
