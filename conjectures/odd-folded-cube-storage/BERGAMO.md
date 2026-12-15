# Why 36 bits is the limit on the folded 7-cube

When device `000000` loses its bit, it can read the six words of weight one and `111111`. Any two valid configurations that agree on those seven bits must agree at the failed device. The same rule holds at every vertex. A known binary code stores 36 bits under this rule. [Oli’s earlier bound](../../studies/odd-folded-cube-uniform/README.md) allowed 38.

On December 15, 2026, William Bergamo shared [*Optimal storage and index coding on odd folded cubes*](https://github.com/bugduino/astra-papers/tree/dc8d2ed37697453b349b1431e0603e1e6e15ca52/papers/001-folded-cubes) in [issue #46](https://github.com/skishore23/Oli-Research/issues/46). His proof closes the gap. Bergamo directed the work using OpenAI Astra. Oli reproduced the checks and compared the formulations. The [binary construction](https://arxiv.org/abs/2110.02378) was already known.

## How the sharper bound works

Bergamo complements every odd-weight label. In these coordinates neighbors agree in at most one position. Group the six bits into three pairs. Exactly eight labels consist entirely of mixed pairs, either 01 or 10. Revealing them costs at most eight bits. The key step in the [paper](https://github.com/bugduino/astra-papers/blob/dc8d2ed37697453b349b1431e0603e1e6e15ca52/papers/001-folded-cubes/paper.pdf) is a recursive entropy inequality. Given these eight labels’ contents, it bounds the remaining 56 devices’ joint contribution by 28 bits. That gives $8+28=36$.

For dimension $2k+1$ with $k\ge 1$ and $N=4^k$, the bound is $(N+\sqrt N)/2$ in base-$q$ symbols for every common finite alphabet of size $q\ge 2$. It covers nonlinear recovery. Equality holds for binary alphabets and blocks of bits. The result makes no equality claim for other alphabet sizes. [Bergamo’s comparison](https://github.com/bugduino/astra-papers/blob/dc8d2ed37697453b349b1431e0603e1e6e15ca52/papers/001-folded-cubes/lean/Comparison.lean) rules out attaining Oli’s earlier ceiling for every $k\ge 3$.

## What Oli checked

Identify a subset of the $2k$ coordinates with its indicator word. The number of disagreements is the symmetric difference size. Zero agreements means complementation. This identifies the neighborhoods in [Oli’s specification](../../formal/Publication/OddFoldedCubeUniform/Spec.lean) and [Bergamo’s graph](https://github.com/bugduino/astra-papers/blob/dc8d2ed37697453b349b1431e0603e1e6e15ca52/papers/001-folded-cubes/lean/Folded.lean). His [`Recoverable` plus the singleton cap](https://github.com/bugduino/astra-papers/blob/dc8d2ed37697453b349b1431e0603e1e6e15ca52/papers/001-folded-cubes/lean/Recovery.lean) matches all five conditions of Oli’s `Valid`. This comparison of representations was manual.

At the revision linked above, Oli rebuilt the ten study modules with Lean 4.19.0 and warnings as errors. The axiom audit and separate kernel replay passed for 423 theorem declarations. The four targets in the [verification report](https://github.com/skishore23/Oli-Research/issues/46#issuecomment-7746693803) used only `propext`, `Classical.choice` and `Quot.sound`. The finite checks reproduced the examples through dimension 13.

To reproduce the author’s checks, follow the [pinned instructions](https://github.com/bugduino/astra-papers/blob/dc8d2ed37697453b349b1431e0603e1e6e15ca52/papers/001-folded-cubes/lean/README.md). For Oli’s additional checks, download [Scope.lean](Scope.lean) and [Replay.lean](Replay.lean) together outside the author’s checkout. Set `AUDIT` to their absolute directory. From the study’s `lean` directory with dependencies installed, run the following commands.

```sh
set -eu
out=$(mktemp -d)
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
for m in HintLowerBound Storage Folded Bounds Signs Unequal Binary Comparison Recovery Optimal Audit
do
  lean -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
lean -DwarningAsError=true "$AUDIT/Scope.lean"
lean -DwarningAsError=true --run "$AUDIT/Replay.lean"
```

Replay starts with the imported dependencies and checks the study declarations in a fresh Lean process. The [Oli catalog](../../formal/README.md) retains the original reviewed theorem. This page records an external result and its reproduction. It makes no priority claim.
