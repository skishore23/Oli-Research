#!/usr/bin/env bash
# Run with Lean 4.36.0 on PATH. Argument 1 is a built Mathlib checkout.
set -euo pipefail
lib=$(cd "$1" && pwd)
src=$(cd "$(dirname "$0")" && pwd)
test "$(lean --short-version)" = 4.36.0
test "$(git -C "$lib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
git -C "$lib" diff --quiet HEAD --
test "$(git hash-object "$2")" = 450a31ad0df135937441eee5a990d310d81af090
test "$(shasum -a 256 "$src/Scope.lean" | cut -d' ' -f1)" = 6dd50a65d38f51f52e7b9c0ed1a2f7ecd8bc65350115808d9ab3378cf3c021dc
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_NUM_THREADS=3
dep_path=$(cd "$lib" && lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$dep_path"
cp "$src"/{Scope,Proof,Audit,Report}.lean "$out/"
if grep -Enw 'sorry|admit|axiom|native_decide|implemented_by' "$out"/*.lean; then exit 1; fi
# Include only the pinned upstream cost definition in this temporary comparison.
{
  echo 'import Scope'
  sed -n '/^def questions /,/^$/p' "$2"
  cat <<'LEAN'
theorem agrees {α : Type} [DecidableEq α] (xs : List α) (s : Finset α) :
    FirstHit.queries xs s = questions xs s := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp only [FirstHit.queries, questions, ih]
LEAN
} > "$out/Compare.lean"
cd "$out"
lean --version
shasum -a 256 Scope.lean Proof.lean Audit.lean Report.lean Compare.lean
flags=(-DwarningAsError=true -DautoImplicit=false)
for m in Scope Proof Audit Compare; do
  lean "${flags[@]}" -o "$m.olean" "$m.lean"
done
{ echo 'import Compare'; cat Report.lean; echo '#print axioms agrees'; } > All.lean
lean "${flags[@]}" All.lean > report
cat report
test "$(wc -l < report)" -eq 15
for n in hits size step lower attained optimum obstruction result meetsTarget emptyGround orderThree duplicate irrelevant missing; do
  grep -Fxq "'FirstHit.$n' depends on axioms: [propext, Classical.choice, Quot.sound]" report
done
grep -Eq "^'agrees' (does not depend on any axioms|depends on axioms: \[propext, Classical.choice, Quot.sound\])$" report
for m in Scope Proof Audit Compare; do LEAN_NUM_THREADS=1 leanchecker -v "$m"; done
echo REPLAY_OK
