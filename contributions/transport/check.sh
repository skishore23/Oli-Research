#!/usr/bin/env bash
# Pass a checkout of the Mathlib version in LeanMFG's v0.1.0 manifest.
set -euo pipefail
lib=$(cd "$1" && pwd)
src=$(cd "$(dirname "$0")" && pwd)
test "$(lean --short-version)" = 4.34.0
test "$(git -C "$lib" rev-parse HEAD)" = 5ed2965256430c3649e86755f9576b54eca72435
git -C "$lib" diff --quiet HEAD --
test "$(shasum -a 256 "$src/Scope.lean" | cut -d' ' -f1)" = 7c12d88397d0955bd05935c4149a7703c1eabe5383ac00088e8dd2e515082337
if grep -Enw 'sorry|admit|axiom|native_decide|implemented_by|unsafe' "$src"/*.lean; then
  exit 1
fi
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_NUM_THREADS=3
deps=$(cd "$lib" && lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$deps"
cp "$src"/{Scope,Proof,Audit,Report}.lean "$out/"
cd "$out"
lean --version
shasum -a 256 Scope.lean Proof.lean Audit.lean Report.lean
flags=(-DautoImplicit=false -DwarningAsError=true)
for m in Scope Proof Audit; do
  lean "${flags[@]}" -o "$m.olean" "$m.lean"
done
lean "${flags[@]}" Report.lean > report
cat report
test "$(wc -l < report)" -eq 9
for t in potential dualBound lower attained permute result meetsTarget splitPlan missingColumn; do
  grep -Fxq "'CloudTransport.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" report
done
for m in Scope Proof Audit; do LEAN_NUM_THREADS=1 leanchecker -v "$m"; done
echo REPLAY_OK
