#!/usr/bin/env bash
# Public mathlib dependencies. Skip if the pinned dependencies are already cached.
set -euo pipefail
cd "$(dirname "$0")"
export MATHLIB_NO_CACHE_ON_UPDATE=1
mapfile -t mods < <(awk '/^import Mathlib\./ {print $2}' R3/*.lean Native/*.lean | sort -u)
lake exe cache get "${mods[@]}"

