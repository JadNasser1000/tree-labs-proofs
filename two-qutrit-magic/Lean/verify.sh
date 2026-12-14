#!/usr/bin/env bash
# Recheck from source on Linux, using the official Lean 4.24.0 toolchain.
set -euo pipefail
umask 077
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.24.0,'
root="$PWD"
mkdir -p Data
cp Native/words.txt Data/words.txt
gzip -dc Check/squares.txt.gz >Data/squares.txt
(cd Native
  ln -sf ../Data/squares.txt squares.txt
  ln -sf ../Check/weights weights
  sha256sum -c DATA.sha256)
lake build R3
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
path="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$root/Native"
IFS=: read -ra dirs <<< "$path"
for p in "${dirs[@]}"; do
    if [[ "$p" = /* ]]; then export LEAN_PATH="$LEAN_PATH:$p"; else export LEAN_PATH="$LEAN_PATH:$root/$p"; fi
done
cd Native
mkdir -p Recheck
compile() {
    local m="$1"
    shift
    echo "Building $m"
    (time lean "$@" -o "$m.olean" "$PWD/$m.lean") 2>&1 | tee "Recheck/$m.log"
}
compile FastC -c FastC.c
compile Packed -c Packed.c
# Both shared libraries are generated entirely from the Lean source in this project.
# Set SHARED=0 for the slower built-in evaluator with no project libraries loaded.
optC=()
optP=()
if [[ "${SHARED:-1}" == 1 ]]; then
    ir="$root/.lake/build/ir/R3"
    leanc -O3 -DLEAN_EXPORTING -shared -fPIC -o libFastC.so FastC.c "$ir/Scatter.c"
    leanc -O3 -DLEAN_EXPORTING -shared -fPIC -o libPacked.so Packed.c FastC.c "$ir/Scatter.c" "$ir/Compute.c"
    optC=(--plugin=./libFastC.so)
    optP=(--plugin=./libPacked.so)
fi
compile CData
compile Control "${optC[@]}"
compile Source
for m in Base ColProof RoutesProof ExpandProof MatrixProof Link; do compile "$m"; done
compile Aux -s 65536
compile Route "${optP[@]}"
compile Join
compile Gain
compile Compare
compile Headline
limit=${JOBS:-3}
[[ "$limit" =~ ^[1-9][0-9]*$ ]] || exit 2
pids=()
finish_batch() {
    local pid
    for pid in "${pids[@]}"; do wait "$pid"; done
    pids=()
}
for m in Block{00..11}; do
    compile "$m" "${optC[@]}" &
    pids+=("$!")
    if (( ${#pids[@]} >= limit )); then finish_batch; fi
done
finish_batch
compile ColumnsAll
compile Val "${optP[@]}"
compile Inspect
compile Final
compile AuditNative
grep -F "'R3.Magic.qutrit_bound' depends on axioms:" Recheck/AuditNative.log
if grep -nE 'sorryAx|error:' Recheck/*.log; then exit 1; fi
echo 'PASS. The unrestricted two-qutrit result uses native_decide. See Recheck/AuditNative.log.'

