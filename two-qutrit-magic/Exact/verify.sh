#!/usr/bin/env bash
set -euo pipefail
p=$(mktemp -d)
trap 'rm -f "$p/verifier"; rmdir "$p"' EXIT
g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover verifier.cpp -lgmpxx -lgmp -o "$p/verifier"
gzip -dc squares.txt.gz | "$p/verifier" weights
