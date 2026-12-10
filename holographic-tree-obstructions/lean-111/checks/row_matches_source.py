"""Check that the Lean table row111 is line 111 of Rota's n=6/rays.txt.

Usage: python3 -I -B checks/row_matches_source.py Ray111/Source.lean rays.txt
The source file is not redistributed here; CI downloads it from the pinned commit and checks
its SHA-256 before running this script.
"""
import re
import sys
from itertools import combinations

lean_path, rays_path = sys.argv[1], sys.argv[2]
LINE = 111
pairs = re.findall(r"\(\{([A-F, ]+)\}, (\d+)\)", open(lean_path, encoding="utf-8").read())
table = [("".join(s.replace(",", " ").split()), int(v)) for s, v in pairs]
cols = ["".join(c) for k in range(1, 7) for c in combinations("ABCDEF", k)]
lines = open(rays_path, encoding="ascii").read().splitlines()
row = [int(x) for x in lines[LINE - 1].split()]
assert len(row) == 63, len(row)
assert [s for s, _ in table] == cols, "subset order differs from the source order"
assert [v for _, v in table] == row, "values differ from the source row"
print(f"PASS: Lean row111 equals line {LINE} of rays.txt on all 63 subsets")
