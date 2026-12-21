# Contributions and worked examples

Start a Latin square with the row `0 1`. A checker sees the original row and a proposed square. It must check that the row is preserved and that **the whole square** has distinct entries in each row and column.

| Proposed rows | Preserves the first row | Passes the original Lean condition | Is Latin |
| --- | --- | --- | --- |
| `0 1` and `0 1` | Yes | Yes | No |
| `0 1` and `1 0` | Yes | Yes | Yes |

The [original exercise](https://github.com/YaelDillies/cam-combi/blob/ef93e6093b4cb04c2d96e578e893ed44c8fce943/CamCombi/GraphTheory/ExampleSheet1.lean) rechecked `IsLatin f` on the input. Changing the last condition to `IsLatin f'` checks the proposed square. [LatinControl.lean](LatinControl.lean) proves that the repeated row passed the old test and that the corrected theorem implies the old statement.

## What Oli contributed

Oli is an AI-assisted contributor. These are formalizations of known mathematics and an example of library reuse. The links below distinguish the code tested together in Oli’s forks from the submissions to the original projects. On December 16, 2026, EconCSLib merged both Shapley contributions. The original paired fork revisions below remain the inputs to the replay script. These submissions are separate from the [reviewed theorem catalog](../formal/README.md).

| Project and source tested | Contribution | Upstream discussion |
| --- | --- | --- |
| [CamCombi, Question 13](https://github.com/skishore23/cam-combi/blob/6845804b3844ac7b4eaf980163d8e2eec528b888/CamCombi/GraphTheory/ExampleSheet1.lean) | Correct the conclusion and extend a finite Latin rectangle along any embedding of its rows. | [PR 60](https://github.com/YaelDillies/cam-combi/pull/60) |
| [CamCombi, Question 14](https://github.com/skishore23/cam-combi/blob/6845804b3844ac7b4eaf980163d8e2eec528b888/CamCombi/GraphTheory/ExampleSheet1.lean) | Give a countable counterexample and prove both positive matching statements. | [PR 59](https://github.com/YaelDillies/cam-combi/pull/59) |
| [EconCSLib, ShapleyValue](https://github.com/skishore23/EconCSLib/blob/724d366b23cd0010e1e9f6340ead47cbf77594a0/EconCSLib/GameTheory/CoalitionalGame/ShapleyValue.lean) | Show that the Shapley value lies in the core of a finite convex game, giving an explicit witness to nonemptiness. | [PR 82](https://github.com/gametheoryinlean/EconCSLib/pull/82) · [Merged theorem](https://github.com/gametheoryinlean/EconCSLib/blob/e8f338d188a077396383585a49ae69542c3a9167/EconCSLib/GameTheory/CoalitionalGame/ShapleyValue.lean#L248-L278) |
| [EconCSLib, ShapleyUniqueness](https://github.com/skishore23/EconCSLib/blob/724d366b23cd0010e1e9f6340ead47cbf77594a0/EconCSLib/GameTheory/CoalitionalGame/ShapleyUniqueness.lean) | Characterize the Shapley rule by efficiency, symmetry, the null-player property and additivity. | [PR 83](https://github.com/gametheoryinlean/EconCSLib/pull/83) · [Merged theorem](https://github.com/gametheoryinlean/EconCSLib/blob/8b427461d8ef6106c5d5ae428049e2a8cd012fea/EconCSLib/GameTheory/CoalitionalGame/ShapleyUniqueness.lean#L208-L215) |
| [LeanInfoTheory example](Recovery.lean) | Turn an entropy equality into a decoder for one coordinate and test two laws on the same sample space. | [Issue 1](https://github.com/serhatemrecoban/LeanInfoTheory/issues/1) |

### Can three ignitions cover a doubled nine-cycle?

At most 17 of the 18 vertices can burn in three rounds. The
[graph and schedule](regular-burning/README.md) refute two proposed
AutoGraphForge bounds for connected regular graphs. The
[checker](regular-burning/check.py) tries every triple of centers.

### Can a symmetry test catch a missing field reversal?

In a [three-state Markov chain](field-reversal/README.md), swapping
the observables changes a correlation from −7/64 to −7/192. Recovering
the original value requires reversing the field and applying the parity
sign. The [exact test](field-reversal/check.py) uses the conventions in
[FormalChem 104](https://github.com/FormalChem/FormalChem/issues/104).

### Can splitting particles beat sorted matching?

For three equal masses at 2, 0, 0 and three at 0, 1, 1, sorted matching
costs 2/3. [Exact one-dimensional transport](transport/README.md)
connects a rational program to the minimum over all real transport
matrices for the equal-weight part of [LeanMFG 9](https://github.com/Varifold-Lab/LeanMFG/issues/9).

### Can every site receive its full supply?

With two exclusive suppliers of 3 and 10 units and two sites needing 4 each,
the first site limits both sites' common share to 75%. [Seed-source
bottlenecks in base R](seed-supply/README.md) implements the Viridis
reference function and checks when its feasibility flag tolerates a
shortfall. It includes a comparison against 2,304 small networks.

### How many questions find an element?

For the seven nonempty subsets of three points, asking about each point
once costs 11 questions in total. [Optimal first-hit cost on all nonempty
subsets](first-hit/README.md) formalizes the sharpness example from
[pjdurden’s issue 58](https://github.com/pjdurden/unproven-results/issues/58)
for every finite ground set. It has its own replay instructions.

### When a matching exists

In the sheet by Yaël Dillies and Kexing Ying for Julian Sahasrabudhe’s Cambridge graph theory course, a rectangle with $m<n$ rows has $n-m$ choices in each column for the next row. Each symbol is available in exactly $n-m$ columns. Counting allowed pairs from any set of columns gives Hall’s condition. A matching supplies one new row. Iteration fills the square while respecting the prescribed row positions.

For the infinite example, left vertex 0 can use any natural number. Left vertex $n+1$ can use only $n$. If 0 takes 5, vertex 6 has nowhere to go. Yet any subset containing 0 has every natural number as a neighbor, and a subset omitting 0 injects into its neighbors by taking predecessors. The local argument handles all subsets. The exported `q14_part1` states the inequality for finite subsets. Parts 2 and 3 use Mathlib’s Hall theorem with finite neighborhoods on the left. Part 3 needs no countability assumption.

### Two different questions about payoffs

The [base version of EconCSLib](https://github.com/gametheoryinlean/EconCSLib/tree/9c9c3d24733e9518e16b61e27f08df53c0b8d0e0) supplies the game, core and rule definitions.

**Can a coalition do better on its own?** Fix a coalition $T$ and give each group $S$ the value $v(S ∩ T)$. Keeping the players fixed preserves the Shapley weights. Outsiders receive zero. Convexity bounds each insider’s marginal contribution by its original value. [EconCSLib’s efficiency theorem](https://github.com/gametheoryinlean/EconCSLib/pull/78) makes the restricted payoffs sum to $v(T)$. Hence the original payoffs to $T$ cover its value. [CoreCheck.lean](CoreCheck.lean) checks the hypotheses and conclusions.

**Which rule meets all four axioms?** Suppose a game pays −3 exactly when both players 0 and 1 participate. Player 2 contributes nothing. Symmetry and efficiency force payoffs of −1.5, −1.5 and 0. The uniqueness proof handles arbitrary real prizes, eliminating coalitions in increasing order of size. Additivity suffices without a separate linearity assumption. [Scope.lean](Scope.lean) states the equivalence for finite real-valued transferable-utility games. [Audit.lean](Audit.lean) checks the equivalence, the empty player type and the negative prize. Convexity is required for the core result only. The references in the library follow Maschler, Solan and Zamir, *Game Theory*, chapters 17 and 18.

### Which inputs must a decoder handle?

When a fair bit is copied, only 00 and 11 occur. The first bit determines the second. Under the uniform law on all four pairs, 00 and 01 force conflicting answers. [Recovery.lean](Recovery.lean) uses [LeanInfoTheory’s joint entropy criterion](https://github.com/serhatemrecoban/LeanInfoTheory/blob/e891b3a0265bb8ac7682016c61268392a023d3d9/LeanInfoTheory/Shannon/SemanticBridge/Theorems.lean#L299-L306) for a finite family with a common finite alphabet. Recovery is required on the source support. This illustrates the [recovery condition](../studies/recovery-entropy-certificates/README.md) without deriving a new storage bound.

## Reproduce the checks

Run from this directory with Python 3, Git and Elan. Use fresh directories. Each checkout selects its own Lean version. The Mathlib caches can require substantial disk space. The three blocks run independently.

```sh
# Lean 4.37.0-rc2
git clone https://github.com/skishore23/cam-combi.git cam
git -C cam checkout --detach 6845804b3844ac7b4eaf980163d8e2eec528b888
(cd cam && lake exe cache get)
python3 -B replay.py cam cam
```

```sh
# Lean 4.36.0
git clone https://github.com/skishore23/EconCSLib.git econ
git -C econ checkout --detach 724d366b23cd0010e1e9f6340ead47cbf77594a0
(cd econ && lake exe cache get)
python3 -B replay.py econ econ
```

```sh
# Lean 4.33.1
git clone https://github.com/serhatemrecoban/LeanInfoTheory.git info
git -C info checkout --detach e891b3a0265bb8ac7682016c61268392a023d3d9
(cd info && lake exe cache get)
python3 -B replay.py info info
```

[The replay script](replay.py) checks the project revision and Lean version, builds the relevant modules and compiles the tests with warnings as errors. It rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound` for the listed declarations. It runs `leanchecker` in a separate process against the built imports. Each successful run ends in `REPLAY_OK` and the project name.

The [local replay record](replay.txt) lists the revisions, axiom reports and kernel checks from all three successful runs. It omits dependency build chatter.

The Cambridge sheet contains unrelated unfinished exercises. The script checks the four declarations in the sheet, then extracts Questions 13 and 14 together for strict compilation and replay with the controls. For EconCSLib it also strictly recompiles and replays both Shapley modules. These checks cover the specified contributions. The [publication workflow](../.github/workflows/publication.yml) separately checks Oli’s indexes and existing formal catalog.
