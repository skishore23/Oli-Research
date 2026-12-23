# Finite stabilization, exact depth-0 obstruction, and intersection-graph separation for iterated Čech contextuality

Consider two four-context hypergraph measurement scenarios whose intersection graphs are **isomorphic** to the exact same 4-vertex, 5-edge diamond graph $K_4 - e$:

- **Scenario $\mathcal{M}_1$ on five measurements $\{0, 1, 2, 3, 4\}$:** maximal contexts $A = \{0, 1\}$, $B = \{1, 2, 3\}$, $C = \{0, 2, 4\}$, and $D = \{3, 4\}$. Notice that $\{A, B, C\}$ form a triangle in the intersection graph $I(\mathcal{M}_1)$ via three *distinct* pairwise overlaps ($1 \in A \cap B$, $2 \in B \cap C$, $0 \in C \cap A$), while $D$ meets $B$ at $3$ and $C$ at $4$ and is disjoint from $A$.
- **Scenario $\mathcal{M}_2$ on six measurements $\{0, 1, 2, 3, 4, 5\}$:** maximal contexts $A' = \{0, 5\}$, $B' = \{0, 1, 2\}$, $C' = \{0, 1, 3\}$, and $D' = \{1, 4\}$. Here $A', B', C'$ share the single measurement $0$, while $B', C', D'$ share the single measurement $1$, and $A' \cap D' = \emptyset$.

Every pairwise overlap is nonempty on the exact same five pairs in both scenarios, so $I(\mathcal{M}_1) \simeq_g I(\mathcal{M}_2) \simeq_g K_4 - e$. Yet their cohomological completeness behavior is **completely opposite** over every nontrivial commutative ring $R$:

1. On $\mathcal{M}_2$, any local section $s_0$ on any context extends to a globally compatible family in two steps via flasqueness (restrict to $\{0\}$, $\{0, 1\}$, or $\{1\}$ to obtain a section on $B' = \{0, 1, 2\}$, then extend independently to $A', C', D'$ across those three subsets of $B'$). Thus $\mathcal{M}_2$ is Graham-acyclic: no possibilistic empirical model on $\mathcal{M}_2$ can be logically or strongly contextual, and iterated Čech cohomology is universally complete already at depth $k = 0$ for every finite outcome assignment $O$ and every nontrivial commutative ring $R$.
2. On $\mathcal{M}_1$ with $\mathrm{Fin}\,3$ outcomes, assign **equality** constraints on $A, B, C$ ($x_i = x_j$ on each context) and **inequality** ($x_3 \ne x_4$) on $D = \{3, 4\}$. No global assignment satisfies all four contexts ($x_3 = x_1 = x_0 = x_4 \ne x_3$), so the model is strongly contextual (`IsSC`). Yet for every nontrivial commutative ring $R$, the Čech 0-cocycle $F_0$ placing the constant pure basis element $[(0, \dots, 0)]$ on $A, B, C$ and the signed combination $[(0, 1)] + [(2, 0)] - [(2, 1)]$ on $D$ has a connected pure-basis locus $U = \{A, B, C\}$ whose induced subgraph in $I(\mathcal{M}_1)$ is a triangle $K_3$ (not acyclic). Because every connected non-path pure locus in $I(\mathcal{M})$ persists forever under iterated joint-model lifting, this model escapes both $\mathrm{CLC}_R^{(k)}$ and $\mathrm{CSC}_R(\mathcal{S}^{(k)})$ at **every** depth $k \in \mathbb{N}$ and over **every** nontrivial commutative ring $R$.

This mechanism turns out to be **exact and universal** across all finite connected measurement scenarios and all nontrivial commutative rings $R$. Rather than needing to run Carù's iterated joint-model hierarchy to unbounded depth $k \to \infty$ (where context sets grow exponentially in $k$), the entire infinite hierarchy **stabilizes completely at depth $|\mathcal{M}| - 1$**, and all-depth escape is characterized **if and only if** a single depth-0 0-cocycle carries a connected non-path pure-basis locus (having either a cycle or a vertex of degree $\ge 3$) in the base intersection graph $I(\mathcal{M})$.

Specifically, `CechCohomologyStabilization.statement` establishes four theorems in pure-kernel Lean 4.36.0 over **every** nontrivial commutative ring $R$:

1. **Unconditional monotonicity, finite stabilization at $|\mathcal{M}| - 1$, and exact depth-0 pure-locus characterization for local contextuality (Part 1):** For every finite connected measurement scenario $\mathcal{M}$, every possibilistic empirical model $\mathcal{S}$, every local section $(C_0, s_0)$ with $s_0 \in \mathcal{S}(C_0)$, and every nontrivial commutative ring $R$:
   - *(Monotonicity, generalizing Carù Proposition 8.3 from $\mathbb{Z}/2\mathbb{Z}$ to all nontrivial commutative rings)*: if $k_1 \le k_2$ and $\mathrm{CLC}_R^{(k_1)}(\mathcal{S}, s_0)$, then $\mathrm{CLC}_R^{(k_2)}(\mathcal{S}, s_0)$.
   - *(Finite stabilization under `IsLC`)*: if $\mathrm{LC}(\mathcal{S}, s_0)$, then
     $$\bigl(\exists k \in \mathbb{N},\; \mathrm{CLC}_R^{(k)}(\mathcal{S}, s_0)\bigr) \iff \mathrm{CLC}_R^{(|\mathcal{M}| - 1)}(\mathcal{S}, s_0).$$
   - *(Exact depth-0 obstruction under `IsLC`)*: if $\mathrm{LC}(\mathcal{S}, s_0)$, then
     $$\bigl(\forall k \in \mathbb{N},\; \neg \mathrm{CLC}_R^{(k)}(\mathcal{S}, s_0)\bigr) \iff \mathrm{HasDepth0PureNonPathWitness}_R(\mathcal{M}, \mathcal{S}, C_0, s_0),$$
     where `HasDepth0PureNonPathWitness` asks for a single depth-0 Čech 0-cocycle $F_0 \in Z^0(\mathcal{M}, F_R \mathcal{S})$ with $F_0(C_0) = [s_0]$ and a subset $U \subseteq \mathcal{M}$ containing $C_0$ on which $F_0$ takes pure basis values, such that the induced intersection graph $I(\mathcal{M})[U]$ is connected and is **not a path** (either it contains a vertex of degree $\ge 3$ or it is not acyclic).
2. **Unconditional monotonicity and finite stabilization at $|\mathcal{M}| - 1$ for strong contextuality (Part 2):** For every finite connected measurement scenario $\mathcal{M}$, every empirical model $\mathcal{S}$, and every nontrivial commutative ring $R$:
   - If $k_1 \le k_2$ and $\mathrm{CSC}_R(\mathcal{S}^{(k_1)})$, then $\mathrm{CSC}_R(\mathcal{S}^{(k_2)})$.
   - $\bigl(\exists k \in \mathbb{N},\; \mathrm{CSC}_R(\mathcal{S}^{(k)})\bigr) \iff \mathrm{CSC}_R(\mathcal{S}^{(|\mathcal{M}| - 1)})$.
3. **Exact sharpness of $|\mathcal{M}| - 1$ for every $m \ge 3$ (Part 3):** For every integer $m \ge 3$, there exists a finite connected measurement scenario $\mathcal{M}$ with $|\mathcal{M}| = m$ (the $m$-cycle $C_m$), a strongly contextual empirical model $\mathcal{S}$ (`Fin 3` outcomes, equality on $m - 1$ edges and inequality on the closing edge), and a local section $(C_0, s_0)$ such that for **every** nontrivial commutative ring $R$:
   $$\neg \mathrm{CLC}_R^{(m-2)}(\mathcal{S}, s_0),\quad \mathrm{CLC}_R^{(m-1)}(\mathcal{S}, s_0),\quad \neg \mathrm{CSC}_R(\mathcal{S}^{(m-2)}),\quad \text{and}\quad \mathrm{CSC}_R(\mathcal{S}^{(m-1)}).$$
   Thus the universal stabilization depth $|\mathcal{M}| - 1$ cannot be lowered by even $1$ for any cover size $m \ge 3$.
4. **Identical-intersection-graph completeness separation on $K_4 - e$ (Part 4):** The two 4-context hypergraphs $\mathcal{M}_1 =$ `k4MinusEIncompleteScenario` and $\mathcal{M}_2 =$ `k4MinusEAcyclicScenario` above satisfy $I(\mathcal{M}_1) \simeq_g I(\mathcal{M}_2)$; $\mathcal{M}_2$ is universally complete at depth $k = 0$ for all finite outcome spaces $O$, empirical models $\mathcal{S}$, and nontrivial commutative rings $R$; and $\mathcal{M}_1$ with `Fin 3` outcomes admits a strongly contextual empirical model escaping both $\mathrm{CLC}_R^{(k)}$ and $\mathrm{CSC}_R(\mathcal{S}^{(k)})$ at all depths $k \in \mathbb{N}$ and over all nontrivial commutative rings $R$.

## Context, prior art, and attribution

This study builds directly on Giovanni Carù's iterated Čech cohomology hierarchy (*"Towards a complete cohomology invariant for non-locality and contextuality"*, [`arXiv:1807.04203`](https://arxiv.org/abs/1807.04203), 2018; Oxford DPhil thesis, 2019), Abramsky–Brandenburger (2011), Abramsky–Mansfield–Barbosa (2012, 2015), Vorob'ev (1962), and our companion study [`studies/cech-cohomology-descent/README.md`](../cech-cohomology-descent/README.md) (Claim #18).

In Carù's preprint, Proposition 8.3 established monotonicity of iterated cohomological contextuality over $R = \mathbb{Z}/2\mathbb{Z}$, Theorem 7.7 (thesis IV.32) proved completeness at depth $m - 1$ on $m$-cycles over $\mathbb{Z}/2\mathbb{Z}$, and Conjecture 9.1 (thesis IV.41) asked whether iterating to arbitrary finite depth $k$ makes the invariant universally complete. Claim #18 refuted Conjecture 9.1 (along with Proposition 8.2 / thesis IV.34 and Theorem 8.4 / thesis IV.36) on $K_4 - e$, generalized cyclic completeness to every nontrivial commutative ring, classified all 1-dimensional (graph) measurement sites as trees or simple cycles, and noted via $\mathcal{M}_{\mathrm{paw}}$ that the tree-or-cycle dichotomy does not apply verbatim to intersection graphs of higher-dimensional hypergraphs.

The present theorem resolves three structural follow-up questions left open by Carù and Claim #18:

1. **When does the infinite hierarchy terminate?** Over every nontrivial commutative ring $R$, it always terminates at depth $|\mathcal{M}| - 1$, and Part 3 proves $|\mathcal{M}| - 1$ is tight for every $m \ge 3$. Consequently, deciding whether a finite empirical model is detected at *some* depth $k \ge 0$ is reduced from an unbounded search over $k \in \mathbb{N}$ to a single fixed depth $k = |\mathcal{M}| - 1$ — and in fact to a depth-0 obstruction check on the base scenario $\mathcal{M}$ itself.
2. **What is the exact obstruction to detection at all depths?** Under `IsLC`, escape at all depths $k \ge 0$ is *equivalent* to the existence of a depth-0 0-cocycle $F_0$ whose pure-basis locus contains a connected non-path subgraph $U \subseteq I(\mathcal{M})$ covering $C_0$. The proof hinges on tracking the line-graph operator `liftSubset` ($U \mapsto \{\{C_1, C_2\} \in \mathcal{M}^{(1)} \mid C_1, C_2 \in U\}$) on the connected context support `ctxSupport` of a surviving depth-$(|\mathcal{M}| - 1)$ section:
   - If $I(\mathcal{M})[U]$ is a **path** (acyclic and max degree $\le 2$), each `liftSubset` step shrinks $|U|$ strictly (`forest_liftSubset_card_lt`) while preserving acyclicity (`liftSubset_isAcyclic`) and max degree $\le 2$ (`liftSubset_not_degGeThree`). Because `IsLC` forces $|U| \le |\mathcal{M}| - 1$ (otherwise $U = \mathcal{M}$ gives a globally compatible family extending $s_0$), after $|\mathcal{M}| - 1$ steps `iterLiftSubset` becomes empty, contradicting the existence of a surviving depth-$(|\mathcal{M}| - 1)$ context $P$ supported inside $U$.
   - Conversely, if $I(\mathcal{M})[U]$ is **connected and not a path**, it contains either a cycle $C_\ell$ ($\ell \ge 3$) or a 3-star $K_{1,3}$; under the line-graph lift `liftSubset`, a cycle maps to a cycle of the same length and a 3-star maps to a triangle $K_3$, so a connected non-path pure-basis locus propagates inductively across every `part2_cocycle_lift` step to all depths $k \ge 0$.
3. **Does the intersection graph $I(\mathcal{M})$ determine universal completeness for hypergraph covers?** Part 4 gives a sharp negative answer using two explicit 4-context hypergraphs with *isomorphic* intersection graphs $I(\mathcal{M}_1) \simeq_g I(\mathcal{M}_2) \simeq_g K_4 - e$, strengthening the $\mathcal{M}_{\mathrm{paw}}$ observation in Claim #18 to a strict identical-intersection-graph separation.

Note also how Part 1 immediately simplifies Part 3: on the $m$-cycle $C_m$, every proper subset $U \subsetneq \mathcal{M}$ induces a subgraph of $C_m$ with max degree $\le 2$ and no cycles (`cycle_proper_subset_is_path`), so no depth-0 pure non-path witness can exist on any strongly contextual model on $C_m$, yielding depth-$(m - 1)$ detection in a few lines directly from Part 1.

*Prior-work attribution (Nucleation NOTE-253 / NOTE-254):* David Marx's *Nucleation* ([NOTE-253](https://github.com/dmarx/nucleation/blob/063bcaa62e668b0592b2933883a16c61a8e1fc4f/record/notes.d/NOTE-253.md) and [NOTE-254](https://github.com/dmarx/nucleation/blob/36fee7ba471ed446363bda30d2d4b3fd6056a5a9/record/notes.d/NOTE-254.md#L172-L177), September 27, 2026) already presents a **written all-depth lifting argument** over arbitrary rings against Carù's Conjecture 9.1 on the Abramsky–Mansfield–Barbosa (AMB) §8 example ([lines 135–150](https://github.com/dmarx/nucleation/blob/063bcaa62e668b0592b2933883a16c61a8e1fc4f/record/notes.d/NOTE-253.md#L135-L150); the depth-4 stopping point applies only to its explicit reported computation), notes the arbitrary-ring observation for Lemma 7.5 (line 81), and gives a separate Table 5 objection to Proposition 8.2 (lines 165–168). Cite NOTE-253 for the earlier lifting idea and all-depth objection; Oli does not claim priority for either, and leaves the earlier argument's correctness and historical priority open. Unlike the AMB example (which NOTE-253 notes lacks CCP under the chordless-cycle reading), Claim #18's diamond witness satisfies chordless CCP. Building on Claim #18's machine-checked lifting infrastructure, the present study adds pure-kernel Lean 4 proofs of universal $|\mathcal{M}| - 1$ finite stabilization over all nontrivial commutative rings, the exact depth-0 pure-locus characterization (`HasDepth0PureNonPathWitness`, stated specifically for logically contextual sections and kept distinct from the alternative existential test in NOTE-253 [line 151](https://github.com/dmarx/nucleation/blob/063bcaa62e668b0592b2933883a16c61a8e1fc4f/record/notes.d/NOTE-253.md#L151)), exact sharpness for all $m \ge 3$, and the $K_4 - e$ identical-intersection-graph separation.

Internal statement-first and post-build checks were automated AI audits (recorded in [`formal/reviews/cech-cohomology-stabilization.json`](../../formal/reviews/cech-cohomology-stabilization.json)); external human specialist peer review and exhaustive archival priority verification remain open. Corrections, simplifications, or pointers to closely related prior work are welcome.

## Proof structure

The pure-kernel Lean 4.36.0 proof is organized into six self-contained modules under [`formal/Publication/CechCohomologyStabilization/`](../../formal/Publication/CechCohomologyStabilization/) (5,527 lines total):

1. **Standalone specification ([`Spec.lean`](../../formal/Publication/CechCohomologyStabilization/Spec.lean), 981 lines):** Defines `MeasScenario`, `EmpiricalModel`, `IsCompatibleFamily`, `IsLC`, `IsSC`, `jointScenario`, `jointModel`, `iterJoint`, `flatten`, `FreeMod`, `resMap`, `delta0`, `delta1`, `gammaObs`, `IsCLC`, `IsCSC`, `IsCLCk`, `intersectionGraph`, `inducedIntersectionGraph`, `HasDepth0PureNonPathWitness`, `k4MinusEIncompleteScenario`, `k4MinusEAcyclicScenario`, and the 4-part `CechCohomologyStabilization.statement` with zero proof dependencies (`import Publication` absent).
2. **Categorical core and cocycle lifting ([`Core.lean`](../../formal/Publication/CechCohomologyStabilization/Core.lean), 1,064 lines):** Proves snake-lemma exactness (`gammaObs_eq_zero_iff`, `not_isCLC_iff`), compatibility lifting/descent (`compatible_lift_iter`, `compatible_descend_iter`, `isCLCk_implies_isLC`, `isCSC_iterJoint_implies_isSC`), `project_cocycle`, and the division-free fiberwise pivot (rank-$\le 2$) 0-cocycle lift (`part2_cocycle_lift`) preserving pure basis elements over every commutative ring $R$.
3. **Monotonicity, finite stabilization, and depth-0 characterization ([`Stabilization.lean`](../../formal/Publication/CechCohomologyStabilization/Stabilization.lean), 1,611 lines):** Defines `HasDegGeThree` and `IsNonPathConnected`, and proves `isCLCk_mono`, `isCSC_mono`, `ctxSupport` connectivity and downward projection (`ctxSupport_connected`, `iter_project_cocycle_all`), acyclic intersection-graph extension (`acyclic_intersectionGraph_extends`), line-graph shrinking and degree/acyclicity preservation (`forest_liftSubset_card_lt`, `liftSubset_not_degGeThree`, `liftSubset_isAcyclic`, `iterLiftSubset_path_card_le`), non-path persistence (`nonPathConnected_liftSubset`, `not_isCLCk_all_of_depth0_witness`), `depth0_witness_of_not_isCLCk_pred`, `part1_local_stabilization` (Part 1), and `part2_strong_stabilization` (Part 2).
4. **Exact sharpness of $|\mathcal{M}| - 1$ for all $m \ge 3$ ([`Tightness.lean`](../../formal/Publication/CechCohomologyStabilization/Tightness.lean), 1,027 lines):** Constructs `cycleScenario m hm` and `cycleEqIneqModel m hm` for every $m \ge 3$, proves `cycleEqIneqModel_isSC`, proves `cycle_proper_subset_is_path` (yielding depth-$(m - 1)$ detection via Part 1), constructs the depth-$(m - 2)$ escaping cocycle by path lifting (`hpath_lift`), and proves `part3_tightness_all_cycles` (Part 3).
5. **Identical-intersection-graph separation on $K_4 - e$ ([`Separation.lean`](../../formal/Publication/CechCohomologyStabilization/Separation.lean), 829 lines):** Proves `k4MinusE_intersectionGraph_iso` ($I(\mathcal{M}_1) \simeq_g I(\mathcal{M}_2)$), `k4MinusEAcyclic_extends` and `k4MinusEAcyclic_complete_zero` (universal depth-0 completeness of $\mathcal{M}_2$), `k4MinusEIncomplete_all_depth_escape` (all-depth escape on $\mathcal{M}_1$ via Part 1's `not_isCLCk_all_of_depth0_witness` on the triangle $U = \{A, B, C\}$), and `part4_identical_intersection_graph_separation` (Part 4).
6. **Top-level assembly ([`Proof.lean`](../../formal/Publication/CechCohomologyStabilization/Proof.lean), 15 lines):** Combines Parts 1–4 into `CechCohomologyStabilization.result : CechCohomologyStabilization.statement`.

## Scope and limitations

- The theorem quantifies over **all** finite connected measurement scenarios `sc : MeasScenario`, all possibilistic empirical models `em : EmpiricalModel sc`, and all nontrivial small commutative rings `R : Type` (`[CommRing R] [Nontrivial R]`).
- As in Claim #18, models are **possibilistic empirical models** (flasque subpresheaves of the finite event sheaf satisfying global sheaf gluing, following Carù §2.1); probabilistic/signed-distribution cohomology is outside the scope of this theorem.
- In Part 1, the finite stabilization equivalence `(∃ k, IsCLCk R k sc em C₀ s₀) ↔ IsCLCk R (sc.M.card - 1) sc em C₀ s₀` and the depth-0 obstruction equivalence `(∀ k, ¬ IsCLCk R k sc em C₀ s₀) ↔ HasDepth0PureNonPathWitness R sc em C₀ s₀ hs₀` are stated under `IsLC sc em C₀ s₀` (when `¬ IsLC`, `IsCLCk` is false at every depth by soundness, so stabilization still holds trivially, while `HasDepth0PureNonPathWitness` holds via the global compatible family whenever $I(\mathcal{M})$ is non-path but fails whenever $I(\mathcal{M})$ is a path — hence the `IsLC` hypothesis is mathematically necessary for the depth-0 characterization).
- Part 4 establishes that the intersection graph $I(\mathcal{M})$ alone does not determine universal completeness for hypergraph covers; a complete hypergraph-level classification of all finite scenarios on which iterated Čech cohomology is universally complete remains an open problem.
- `CechCohomologyStabilization.result` depends strictly on `[propext, Classical.choice, Quot.sound]`, contains zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, or `implemented_by`, compiles with `warningAsError = true`, and passes separate kernel replay via `leanchecker -v` on all six modules (`Spec`, `Core`, `Stabilization`, `Tightness`, `Separation`, `Proof`, all exit `0`).

## Reproduction

```bash
cd formal
lake build Publication.CechCohomologyStabilization.Proof
for m in Spec Core Stabilization Tightness Separation Proof; do
  lake env leanchecker -v "Publication.CechCohomologyStabilization.$m"
done
```

<!-- BEGIN LEAN CLAIM -->

## Lean-checked claim

```lean
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel

namespace CechCohomologyStabilization

open scoped BigOperators

/-!
# Depth-0 Pure-Locus Characterization, Universal Stabilization at `|M| - 1`, and
# Identical-Intersection-Graph Completeness Separation for Iterated Čech Contextuality

Standalone formal specification for:
1. Universal monotonicity (generalizing Carù `arXiv:1807.04203`, Proposition 8.3 to every
   nontrivial commutative ring `R`), exact finite stabilization at depth `k = |M| - 1`, and
   exact depth-0 pure-locus characterization (`HasDepth0PureNonPathWitness`) of all-depth
   escape for logically contextual sections on arbitrary finite connected measurement covers.
2. Unconditional monotonicity and finite stabilization at depth `k = |M| - 1` for strong
   cohomological contextuality (`IsCSC`) on arbitrary finite connected measurement covers.
3. Exact tightness of depth `|M| - 1` for every `m ≥ 3` (attained by the `m`-cycle).
4. Identical-intersection-graph completeness separation: two explicit 4-context hypergraphs
   (on `Fin 5` and `Fin 6`) with isomorphic intersection graphs (`K₄ - e`), one universally
   complete at depth `0` and the other strongly contextual and incomplete at every depth `k ≥ 0`
   over every nontrivial commutative ring `R`.
-/

/-- A finite connected measurement scenario `(X, M, (O_x))` (Abramsky–Brandenburger 2011;
Carù `arXiv:1807.04203`, §2.1). -/
structure MeasScenario where
  /-- Finite set of measurement labels. -/
  X : Type
  [finX : Fintype X]
  [decX : DecidableEq X]
  /-- Measurement cover: nonempty antichain of nonempty maximal contexts covering `X`. -/
  M : Finset (Finset X)
  /-- Finite outcome space for each measurement. -/
  O : X → Type
  [finO : ∀ x, Fintype (O x)]
  [decO : ∀ x, DecidableEq (O x)]
  nonempty_cover : M.Nonempty
  nonempty_ctx : ∀ C ∈ M, C.Nonempty
  antichain : ∀ C ∈ M, ∀ C' ∈ M, C ⊆ C' → C = C'
  covers : ∀ x : X, ∃ C ∈ M, x ∈ C
  connected : ∀ C ∈ M, ∀ C' ∈ M,
    Relation.ReflTransGen (fun A B => A ∈ M ∧ B ∈ M ∧ (A ∩ B).Nonempty) C C'

attribute [instance] MeasScenario.finX MeasScenario.decX MeasScenario.finO MeasScenario.decO

/-- The type of maximal measurement contexts of `sc`. -/
abbrev Ctx (sc : MeasScenario) : Type := {C : Finset sc.X // C ∈ sc.M}

/-- Local sections of the event sheaf `ℰ(U) = ∏_{x ∈ U} O_x`. -/
abbrev Section (sc : MeasScenario) (U : Finset sc.X) : Type :=
  (x : {x : sc.X // x ∈ U}) → sc.O x.1

/-- Restriction map `ρ_U^V : ℰ(V) → ℰ(U)` for `U ⊆ V`. -/
def restrictSec {sc : MeasScenario} {U V : Finset sc.X} (h : U ⊆ V)
    (s : Section sc V) : Section sc U :=
  fun x => s ⟨x.1, h x.2⟩

/-- A possibilistic empirical model `𝒮 ↪ ℰ` on `sc`: a subpresheaf of the event sheaf that is
nonempty on maximal contexts, flasque beneath the cover, and satisfies global sheaf gluing
(Carù `arXiv:1807.04203`, §2.1). -/
structure EmpiricalModel (sc : MeasScenario) where
  S : (U : Finset sc.X) → Finset (Section sc U)
  presheaf : ∀ {U V : Finset sc.X} (h : U ⊆ V) (s : Section sc V),
    s ∈ S V → restrictSec h s ∈ S U
  nonempty_ctx : ∀ C ∈ sc.M, (S C).Nonempty
  flasque : ∀ C ∈ sc.M, ∀ {U V : Finset sc.X} (hUV : U ⊆ V), V ⊆ C →
    ∀ s ∈ S U, ∃ t ∈ S V, restrictSec hUV t = s
  sheaf_global : ∀ g : Section sc Finset.univ,
    (∀ C ∈ sc.M, restrictSec (Finset.subset_univ C) g ∈ S C) → g ∈ S Finset.univ

/-- A compatible family `{s_C ∈ 𝒮(C)}_{C ∈ M}` for `em`. -/
def IsCompatibleFamily (sc : MeasScenario) (em : EmpiricalModel sc)
    (f : (C : Ctx sc) → Section sc C.1) : Prop :=
  (∀ C : Ctx sc, f C ∈ em.S C.1) ∧
  (∀ C C' : Ctx sc,
    restrictSec Finset.inter_subset_left (f C) =
    restrictSec Finset.inter_subset_right (f C'))

/-- Logical (possibilistic) contextuality `LC(𝒮, s₀)`: `s₀` extends to no compatible family. -/
def IsLC (sc : MeasScenario) (em : EmpiricalModel sc)
    (C₀ : Ctx sc) (s₀ : Section sc C₀.1) : Prop :=
  ¬ ∃ f, IsCompatibleFamily sc em f ∧ f C₀ = s₀

/-- Strong contextuality `SC(𝒮)`: every local section is logically contextual. -/
def IsSC (sc : MeasScenario) (em : EmpiricalModel sc) : Prop :=
  ∀ (C₀ : Ctx sc) (s₀ : Section sc C₀.1), s₀ ∈ em.S C₀.1 → IsLC sc em C₀ s₀

/-! ### First and iterated joint scenarios and joint models (Carù §4) -/

private lemma exists_intersecting_ne {sc : MeasScenario} (hcard : 2 ≤ sc.M.card) (C : Ctx sc) :
    ∃ C' : Ctx sc, C ≠ C' ∧ (C.1 ∩ C'.1).Nonempty := by
  have h1 : 1 < sc.M.card := by omega
  obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp h1
  have hne : ∃ D : Ctx sc, D ≠ C := by
    by_cases hCA : C.1 = A
    · exact ⟨⟨B, hB⟩, fun h => hAB (hCA.symm.trans (congrArg Subtype.val h).symm)⟩
    · exact ⟨⟨A, hA⟩, fun h => hCA (congrArg Subtype.val h).symm⟩
  obtain ⟨D, hDC⟩ := hne
  have hrel := sc.connected C.1 C.2 D.1 D.2
  -- Walk from C to D; find the first step leaving C.
  suffices ∀ A B, Relation.ReflTransGen (fun U V => U ∈ sc.M ∧ V ∈ sc.M ∧ (U ∩ V).Nonempty) A B →
      A ≠ B → ∃ E ∈ sc.M, A ≠ E ∧ (A ∩ E).Nonempty by
    obtain ⟨E, hEM, hCE, hinter⟩ := this C.1 D.1 hrel (fun h => hDC (Subtype.ext h.symm))
    exact ⟨⟨E, hEM⟩, fun h => hCE (congrArg Subtype.val h), hinter⟩
  intro A B hwalk hABne
  induction hwalk with
  | refl => exact False.elim (hABne rfl)
  | @tail U V hAU hUV ih =>
    by_cases hAUeq : A = U
    · subst hAUeq
      exact ⟨V, hUV.2.1, hABne, hUV.2.2⟩
    · exact ih hAUeq

private lemma reflTransGen_ne_step {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen (fun x y => x ≠ y ∧ r x y) a b := by
  classical
  induction h with
  | refl => exact .refl
  | @tail x y _ hxy ih =>
    by_cases hEq : x = y
    · subst hEq; exact ih
    · exact ih.tail ⟨hEq, hxy⟩

section JointConstruction

open Classical

/-- The first joint scenario `sc^{(1)}` (Carù Definition 4.1). -/
noncomputable def jointScenario (sc : MeasScenario) : MeasScenario where
  X := Ctx sc
  M :=
    if sc.M.card = 1 then
      Finset.univ.image (fun C : Ctx sc => ({C} : Finset (Ctx sc)))
    else
      Finset.univ.filter (fun P : Finset (Ctx sc) =>
        ∃ C C' : Ctx sc, C ≠ C' ∧ (C.1 ∩ C'.1).Nonempty ∧ P = {C, C'})
  O := fun C => Section sc C.1
  nonempty_cover := by
    by_cases h1 : sc.M.card = 1
    · simp only [h1, ↓reduceIte]
      obtain ⟨C, hC⟩ := sc.nonempty_cover
      exact ⟨{⟨C, hC⟩}, Finset.mem_image.mpr ⟨⟨C, hC⟩, Finset.mem_univ _, rfl⟩⟩
    · simp only [h1, ↓reduceIte]
      have hpos : 0 < sc.M.card := Finset.card_pos.mpr sc.nonempty_cover
      have h2 : 2 ≤ sc.M.card := by omega
      obtain ⟨C, hC⟩ := sc.nonempty_cover
      obtain ⟨C', hne, hinter⟩ := exists_intersecting_ne h2 ⟨C, hC⟩
      refine ⟨{⟨C, hC⟩, C'}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨C, hC⟩, C', hne, hinter, rfl⟩⟩
  nonempty_ctx := by
    intro P hP
    by_cases h1 : sc.M.card = 1
    · simp only [h1, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hP
      obtain ⟨C, rfl⟩ := hP
      exact Finset.singleton_nonempty C
    · simp only [h1, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      obtain ⟨C, C', _, _, rfl⟩ := hP
      exact ⟨C, Finset.mem_insert_self C {C'}⟩
  antichain := by
    intro P hP Q hQ hPQ
    by_cases h1 : sc.M.card = 1
    · simp only [h1, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hP hQ
      obtain ⟨C, rfl⟩ := hP
      obtain ⟨D, rfl⟩ := hQ
      have hCD : C = D := Finset.mem_singleton.mp (hPQ (Finset.mem_singleton_self C))
      rw [hCD]
    · simp only [h1, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ
      obtain ⟨C₁, C₂, hne₁, _, rfl⟩ := hP
      obtain ⟨D₁, D₂, hne₂, _, rfl⟩ := hQ
      apply Finset.eq_of_subset_of_card_le hPQ
      rw [Finset.card_pair hne₁, Finset.card_pair hne₂]
  covers := by
    intro C
    by_cases h1 : sc.M.card = 1
    · refine ⟨{C}, ?_, Finset.mem_singleton_self C⟩
      simp only [h1, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨C, rfl⟩
    · have hpos : 0 < sc.M.card := Finset.card_pos.mpr sc.nonempty_cover
      have h2 : 2 ≤ sc.M.card := by omega
      obtain ⟨C', hne, hinter⟩ := exists_intersecting_ne h2 C
      refine ⟨{C, C'}, ?_, Finset.mem_insert_self C {C'}⟩
      simp only [h1, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨C, C', hne, hinter, rfl⟩
  connected := by
    intro P hP Q hQ
    by_cases h1 : sc.M.card = 1
    · simp only [h1, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hP hQ
      obtain ⟨C, rfl⟩ := hP
      obtain ⟨D, rfl⟩ := hQ
      have hEq : C = D := by
        obtain ⟨A, hA⟩ := Finset.card_eq_one.mp h1
        have hCA : C.1 = A := Finset.mem_singleton.mp (hA ▸ C.2)
        have hDA : D.1 = A := Finset.mem_singleton.mp (hA ▸ D.2)
        exact Subtype.ext (hCA.trans hDA.symm)
      subst hEq
      exact .refl
    · simp only [h1, ↓reduceIte] at hP hQ ⊢
      have hP' := (Finset.mem_filter.mp hP).2
      have hQ' := (Finset.mem_filter.mp hQ).2
      obtain ⟨C₁, C₂, hne₁, hinter₁, rfl⟩ := hP'
      obtain ⟨D₁, D₂, hne₂, hinter₂, rfl⟩ := hQ'
      have hwalk := reflTransGen_ne_step (sc.connected C₁.1 C₁.2 D₁.1 D₁.2)
      suffices ∀ (B : Finset sc.X) (hB : B ∈ sc.M),
          Relation.ReflTransGen (fun U V => U ≠ V ∧ U ∈ sc.M ∧ V ∈ sc.M ∧ (U ∩ V).Nonempty) C₁.1 B →
          ∃ R, R ∈ Finset.univ.filter (fun P : Finset (Ctx sc) =>
            ∃ C C' : Ctx sc, C ≠ C' ∧ (C.1 ∩ C'.1).Nonempty ∧ P = {C, C'}) ∧
            (⟨B, hB⟩ : Ctx sc) ∈ R ∧
            Relation.ReflTransGen
              (fun A B =>
                A ∈ Finset.univ.filter (fun P : Finset (Ctx sc) =>
                  ∃ C C' : Ctx sc, C ≠ C' ∧ (C.1 ∩ C'.1).Nonempty ∧ P = {C, C'}) ∧
                B ∈ Finset.univ.filter (fun P : Finset (Ctx sc) =>
                  ∃ C C' : Ctx sc, C ≠ C' ∧ (C.1 ∩ C'.1).Nonempty ∧ P = {C, C'}) ∧
                (A ∩ B).Nonempty)
              ({C₁, C₂} : Finset (Ctx sc)) R by
        obtain ⟨R, hRM, hD₁R, hCR⟩ := this D₁.1 D₁.2 hwalk
        exact hCR.tail ⟨hRM, hQ, ⟨D₁, Finset.mem_inter.mpr ⟨hD₁R, Finset.mem_insert_self D₁ {D₂}⟩⟩⟩
      intro B hB hw
      induction hw with
      | refl =>
        exact ⟨{C₁, C₂}, hP, Finset.mem_insert_self C₁ {C₂}, .refl⟩
      | @tail U V _ hUV ih =>
        obtain ⟨hUVne, hUM, hVM, hUVinter⟩ := hUV
        obtain ⟨R, hRM, hUR, hCR⟩ := ih hUM
        let pairUV : Finset (Ctx sc) := {⟨U, hUM⟩, ⟨V, hVM⟩}
        have hpairM : pairUV ∈ Finset.univ.filter (fun P : Finset (Ctx sc) =>
            ∃ C C' : Ctx sc, C ≠ C' ∧ (C.1 ∩ C'.1).Nonempty ∧ P = {C, C'}) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨U, hUM⟩, ⟨V, hVM⟩,
            fun h => hUVne (congrArg Subtype.val h), hUVinter, rfl⟩
        refine ⟨pairUV, hpairM, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          hCR.tail ⟨hRM, hpairM, ⟨⟨U, hUM⟩, Finset.mem_inter.mpr ⟨hUR, Finset.mem_insert_self _ _⟩⟩⟩⟩

/-- Membership in `(jointScenario sc).M` when `sc.M.card = 1`. -/
lemma mem_jointScenario_M_of_card_eq_one {sc : MeasScenario} (h1 : sc.M.card = 1)
    {P : Finset (Ctx sc)} :
    P ∈ (jointScenario sc).M ↔ ∃ C : Ctx sc, P = {C} := by
  classical
  change P ∈ (if sc.M.card = 1 then
      Finset.univ.image (fun C : Ctx sc => ({C} : Finset (Ctx sc)))
    else
      Finset.univ.filter (fun P : Finset (Ctx sc) =>
        ∃ C C' : Ctx sc, C ≠ C' ∧ (C.1 ∩ C'.1).Nonempty ∧ P = {C, C'})) ↔ _
  simp only [h1, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

/-- Membership in `(jointScenario sc).M` when `sc.M.card ≠ 1`. -/
lemma mem_jointScenario_M_of_card_ne_one {sc : MeasScenario} (h1 : sc.M.card ≠ 1)
    {P : Finset (Ctx sc)} :
    P ∈ (jointScenario sc).M ↔
      ∃ C C' : Ctx sc, C ≠ C' ∧ (C.1 ∩ C'.1).Nonempty ∧ P = {C, C'} := by
  classical
  change P ∈ (if sc.M.card = 1 then
      Finset.univ.image (fun C : Ctx sc => ({C} : Finset (Ctx sc)))
    else
      Finset.univ.filter (fun P : Finset (Ctx sc) =>
        ∃ C C' : Ctx sc, C ≠ C' ∧ (C.1 ∩ C'.1).Nonempty ∧ P = {C, C'})) ↔ _
  simp only [h1, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mk_pair_joint_sec {sc : MeasScenario} {em : EmpiricalModel sc}
    {A B : Ctx sc} (hAB : A ≠ B)
    (sA : Section sc A.1) (hsA : sA ∈ em.S A.1)
    (sB : Section sc B.1) (hsB : sB ∈ em.S B.1)
    (hagree : restrictSec Finset.inter_subset_right sB = restrictSec Finset.inter_subset_left sA) :
    ∃ t : Section (jointScenario sc) {A, B},
      (∀ C : {C : Ctx sc // C ∈ ({A, B} : Finset (Ctx sc))}, t C ∈ em.S C.1.1) ∧
      (∀ C C' : {C : Ctx sc // C ∈ ({A, B} : Finset (Ctx sc))},
        restrictSec Finset.inter_subset_left (t C) =
        restrictSec Finset.inter_subset_right (t C')) ∧
      t ⟨A, Finset.mem_insert_self A {B}⟩ = sA ∧
      t ⟨B, Finset.mem_insert_of_mem (Finset.mem_singleton_self B)⟩ = sB := by
  let t : (x : {x : Ctx sc // x ∈ ({A, B} : Finset (Ctx sc))}) → Section sc x.1.1 := fun x =>
    if h : x.1 = A then h.symm ▸ sA
    else
      have h' : x.1 = B := Finset.mem_singleton.mp ((Finset.mem_insert.mp x.2).resolve_left h)
      h'.symm ▸ sB
  have htA : t ⟨A, Finset.mem_insert_self A {B}⟩ = sA := by
    simp [t]
  have htB : t ⟨B, Finset.mem_insert_of_mem (Finset.mem_singleton_self B)⟩ = sB := by
    simp [t, hAB.symm]
  refine ⟨t, ?_, ?_, htA, htB⟩
  · intro x
    rcases x with ⟨v, hv⟩
    rcases Finset.mem_insert.mp hv with hvA | hvB
    · subst hvA; rw [htA]; exact hsA
    · have hvB' : v = B := Finset.mem_singleton.mp hvB
      subst hvB'; rw [htB]; exact hsB
  · intro x y
    rcases x with ⟨vx, hx⟩
    rcases y with ⟨vy, hy⟩
    rcases Finset.mem_insert.mp hx with hxA | hxB <;>
    rcases Finset.mem_insert.mp hy with hyA | hyB
    · subst hxA; subst hyA; rfl
    · have hyB' : vy = B := Finset.mem_singleton.mp hyB
      subst hxA; subst hyB'
      rw [htA, htB, hagree]
    · have hxB' : vx = B := Finset.mem_singleton.mp hxB
      subst hxB'; subst hyA
      rw [htB, htA]
      funext z
      have hz' : z.1 ∈ vx.1 ∩ vy.1 := z.2
      have hz'' : z.1 ∈ vy.1 ∩ vx.1 := Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hz').2, (Finset.mem_inter.mp hz').1⟩
      exact congrFun hagree ⟨z.1, hz''⟩
    · have hxB' : vx = B := Finset.mem_singleton.mp hxB
      have hyB' : vy = B := Finset.mem_singleton.mp hyB
      subst hxB'; subst hyB'
      rfl

private noncomputable def jointS (sc : MeasScenario) (em : EmpiricalModel sc)
    (U : Finset (jointScenario sc).X) : Finset (Section (jointScenario sc) U) :=
  Finset.univ.filter (fun t : Section (jointScenario sc) U =>
    (∀ C : {C : (jointScenario sc).X // C ∈ U}, t C ∈ em.S C.1.1) ∧
    (∀ C C' : {C : (jointScenario sc).X // C ∈ U},
      restrictSec Finset.inter_subset_left (t C) =
      restrictSec Finset.inter_subset_right (t C')))

private lemma mem_jointS {sc : MeasScenario} {em : EmpiricalModel sc}
    {U : Finset (jointScenario sc).X} {t : Section (jointScenario sc) U} :
    t ∈ jointS sc em U ↔
      (∀ C : {C : (jointScenario sc).X // C ∈ U}, t C ∈ em.S C.1.1) ∧
      (∀ C C' : {C : (jointScenario sc).X // C ∈ U},
        restrictSec Finset.inter_subset_left (t C) =
        restrictSec Finset.inter_subset_right (t C')) := by
  simp only [jointS, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The first joint model `𝒮^{(1)}` on `sc^{(1)}` (Carù Definition 4.4). -/
noncomputable def jointModel (sc : MeasScenario) (em : EmpiricalModel sc) :
    EmpiricalModel (jointScenario sc) where
  S := jointS sc em
  presheaf := by
    intro U V hUV t ht
    rw [mem_jointS] at ht ⊢
    exact ⟨fun C => ht.1 ⟨C.1, hUV C.2⟩, fun C C' => ht.2 ⟨C.1, hUV C.2⟩ ⟨C'.1, hUV C'.2⟩⟩
  nonempty_ctx := by
    intro P hP
    by_cases h1 : sc.M.card = 1
    · obtain ⟨C, hPeq⟩ := (mem_jointScenario_M_of_card_eq_one h1).mp hP
      have hPeq' : P = ({C} : Finset (Ctx sc)) := hPeq
      subst hPeq'
      obtain ⟨s, hs⟩ := em.nonempty_ctx C.1 C.2
      let t : Section (jointScenario sc) ({C} : Finset (Ctx sc)) :=
        fun x => (Finset.mem_singleton.mp x.2).symm ▸ s
      refine ⟨t, mem_jointS.mpr ⟨?_, ?_⟩⟩
      · intro x; rcases x with ⟨v, hv⟩; obtain rfl := Finset.mem_singleton.mp hv; exact hs
      · intro x y; rcases x with ⟨vx, hx⟩; rcases y with ⟨vy, hy⟩
        obtain rfl := Finset.mem_singleton.mp hx; obtain rfl := Finset.mem_singleton.mp hy; rfl
    · obtain ⟨C, C', hne, _, hPeq⟩ := (mem_jointScenario_M_of_card_ne_one h1).mp hP
      have hPeq' : P = ({C, C'} : Finset (Ctx sc)) := hPeq
      subst hPeq'
      obtain ⟨sC, hsC⟩ := em.nonempty_ctx C.1 C.2
      obtain ⟨sC', hsC', hagree⟩ := em.flasque C'.1 C'.2 Finset.inter_subset_right
        (Finset.Subset.refl _) _ (em.presheaf Finset.inter_subset_left sC hsC)
      obtain ⟨t, ht1, ht2, _, _⟩ := mk_pair_joint_sec hne sC hsC sC' hsC' hagree
      exact ⟨t, mem_jointS.mpr ⟨ht1, ht2⟩⟩
  flasque := by
    intro P hP U V hUV hVP s hs
    by_cases hUeqV : U = V
    · subst hUeqV; exact ⟨s, hs, rfl⟩
    · by_cases hUempty : U = ∅
      · subst hUempty
        have hPne : ∃ t : Section (jointScenario sc) P,
            (∀ C : {C : Ctx sc // C ∈ P}, t C ∈ em.S C.1.1) ∧
            (∀ C C' : {C : Ctx sc // C ∈ P},
              restrictSec Finset.inter_subset_left (t C) =
              restrictSec Finset.inter_subset_right (t C')) := by
          by_cases h1 : sc.M.card = 1
          · obtain ⟨C, hPeq⟩ := (mem_jointScenario_M_of_card_eq_one h1).mp hP
            have hPeq' : P = ({C} : Finset (Ctx sc)) := hPeq
            subst hPeq'
            obtain ⟨sC, hsC⟩ := em.nonempty_ctx C.1 C.2
            let t : Section (jointScenario sc) ({C} : Finset (Ctx sc)) :=
              fun x => (Finset.mem_singleton.mp x.2).symm ▸ sC
            refine ⟨t, ?_, ?_⟩
            · intro x; rcases x with ⟨v, hv⟩; obtain rfl := Finset.mem_singleton.mp hv; exact hsC
            · intro x y; rcases x with ⟨vx, hx⟩; rcases y with ⟨vy, hy⟩
              obtain rfl := Finset.mem_singleton.mp hx; obtain rfl := Finset.mem_singleton.mp hy; rfl
          · obtain ⟨C, C', hne, _, hPeq⟩ := (mem_jointScenario_M_of_card_ne_one h1).mp hP
            have hPeq' : P = ({C, C'} : Finset (Ctx sc)) := hPeq
            subst hPeq'
            obtain ⟨sC, hsC⟩ := em.nonempty_ctx C.1 C.2
            obtain ⟨sC', hsC', hagree⟩ := em.flasque C'.1 C'.2 Finset.inter_subset_right
              (Finset.Subset.refl _) _ (em.presheaf Finset.inter_subset_left sC hsC)
            obtain ⟨t, ht1, ht2, _, _⟩ := mk_pair_joint_sec hne sC hsC sC' hsC' hagree
            exact ⟨t, ht1, ht2⟩
        obtain ⟨tP, htP1, htP2⟩ := hPne
        refine ⟨restrictSec hVP tP, mem_jointS.mpr ⟨fun C => htP1 ⟨C.1, hVP C.2⟩,
          fun C C' => htP2 ⟨C.1, hVP C.2⟩ ⟨C'.1, hVP C'.2⟩⟩, ?_⟩
        funext x; exact False.elim (Finset.notMem_empty x.1 x.2)
      · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUempty
        have hlt : U.card < V.card := Finset.card_lt_card (lt_of_le_of_ne hUV hUeqV)
        have hVleP : V.card ≤ P.card := Finset.card_le_card hVP
        by_cases h1 : sc.M.card = 1
        · obtain ⟨C, hPeq⟩ := (mem_jointScenario_M_of_card_eq_one h1).mp hP
          have hPcard : P.card = 1 := by
            have hPeq' : P = ({(C : (jointScenario sc).X)} : Finset (jointScenario sc).X) := hPeq
            rw [hPeq']
            exact Finset.card_singleton (C : (jointScenario sc).X)
          have hUpos : 1 ≤ U.card := Finset.card_pos.mpr hUne
          omega
        · obtain ⟨C, C', hne, _, hPeq⟩ := (mem_jointScenario_M_of_card_ne_one h1).mp hP
          have hPcard : P.card = 2 := by
            have hPeq' : P = ({(C : (jointScenario sc).X), (C' : (jointScenario sc).X)} :
                Finset (jointScenario sc).X) := hPeq
            rw [hPeq']
            exact Finset.card_pair (show (C : (jointScenario sc).X) ≠ C' from hne)
          have hUcard : U.card = 1 := by
            have := Finset.card_pos.mpr hUne; omega
          have hVeqP : V = P := Finset.eq_of_subset_of_card_le hVP (by omega)
          subst hVeqP
          obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp hUcard
          have hA_in : A ∈ ({C, C'} : Finset (Ctx sc)) := hPeq ▸ hUV (Finset.mem_singleton_self A)
          obtain ⟨B, hAB, hpair⟩ : ∃ B : Ctx sc, A ≠ B ∧ (V : Finset (Ctx sc)) = {A, B} := by
            rcases Finset.mem_insert.mp hA_in with rfl | hAC'
            · exact ⟨C', hne, hPeq⟩
            · obtain rfl := Finset.mem_singleton.mp hAC'
              exact ⟨C, hne.symm, hPeq.trans (Finset.pair_comm C A)⟩
          have hVpair : V = ({A, B} : Finset (Ctx sc)) := hpair
          subst hVpair
          rw [mem_jointS] at hs
          have hsA : s ⟨A, Finset.mem_singleton_self A⟩ ∈ em.S A.1 :=
            hs.1 ⟨A, Finset.mem_singleton_self A⟩
          obtain ⟨sB, hsB, hagree⟩ := em.flasque B.1 B.2 Finset.inter_subset_right
            (Finset.Subset.refl _) _ (em.presheaf Finset.inter_subset_left _ hsA)
          obtain ⟨t, ht1, ht2, htA, _⟩ := mk_pair_joint_sec hAB _ hsA sB hsB hagree
          refine ⟨t, mem_jointS.mpr ⟨ht1, ht2⟩, ?_⟩
          funext x; rcases x with ⟨v, hv⟩; obtain rfl := Finset.mem_singleton.mp hv
          exact htA
  sheaf_global := by
    intro g hg
    rw [mem_jointS]
    refine ⟨?_, ?_⟩
    · intro C
      obtain ⟨P, hPM, hCP⟩ := (jointScenario sc).covers C.1
      exact (mem_jointS.mp (hg P hPM)).1 ⟨C.1, hCP⟩
    · intro C C'
      by_cases hEq : C.1 = C'.1
      · rcases C with ⟨v, hv⟩; rcases C' with ⟨v', hv'⟩; dsimp at hEq; subst hEq; rfl
      · by_cases hinter : (C.1.1 ∩ C'.1.1).Nonempty
        · have hne1 : sc.M.card ≠ 1 := by
            intro h1
            obtain ⟨A, hA⟩ := Finset.card_eq_one.mp h1
            have hC1 : C.1.1 = A := Finset.mem_singleton.mp (hA ▸ C.1.2)
            have hC2 : C'.1.1 = A := Finset.mem_singleton.mp (hA ▸ C'.1.2)
            exact hEq (Subtype.ext (hC1.trans hC2.symm))
          have hPM : ({C.1, C'.1} : Finset (Ctx sc)) ∈ (jointScenario sc).M :=
            (mem_jointScenario_M_of_card_ne_one hne1).mpr ⟨C.1, C'.1, hEq, hinter, rfl⟩
          exact (mem_jointS.mp (hg _ hPM)).2
            ⟨C.1, Finset.mem_insert_self _ _⟩
            ⟨C'.1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        · funext x
          exact False.elim (hinter ⟨x.1, x.2⟩)

/-- Membership characterization for `(jointModel sc em).S U`. -/
lemma mem_jointModel_S (sc : MeasScenario) (em : EmpiricalModel sc)
    (U : Finset (Ctx sc)) (t : Section (jointScenario sc) U) :
    t ∈ (jointModel sc em).S U ↔
      (∀ C : {C : Ctx sc // C ∈ U}, t C ∈ em.S C.1.1) ∧
      (∀ C C' : {C : Ctx sc // C ∈ U},
        restrictSec Finset.inter_subset_left (t C) =
        restrictSec Finset.inter_subset_right (t C')) :=
  mem_jointS

end JointConstruction

/-- A measurement scenario together with a possibilistic empirical model on it. -/
abbrev ModelPair : Type 1 := Σ sc : MeasScenario, EmpiricalModel sc

/-- One iteration of Carù's joint-model operator `(sc, 𝒮) ↦ (sc^{(1)}, 𝒮^{(1)})`. -/
noncomputable def stepJoint (p : ModelPair) : ModelPair :=
  ⟨jointScenario p.1, jointModel p.1 p.2⟩

/-- The `k`-th iterated joint model `(sc^{(k)}, 𝒮^{(k)})` (Carù Definitions 4.3 & 4.5). -/
noncomputable def iterJoint : ℕ → ModelPair → ModelPair
  | 0, p => p
  | k + 1, p => stepJoint (iterJoint k p)

/-- A pointed local section `(C, s)` at a maximal context `C ∈ sc.M`. -/
abbrev LocalSec (sc : MeasScenario) : Type := Σ C : Ctx sc, Section sc C.1

/-- `flatten` of a section `t` at depth `k`: the finite set of base-level local sections
appearing inside `t` (Carù Remark 4.4). -/
noncomputable def flatten : (k : ℕ) → (p : ModelPair) →
    (P : Ctx (iterJoint k p).1) → Section (iterJoint k p).1 P.1 → Finset (LocalSec p.1)
  | 0, _, P, t => {⟨P, t⟩}
  | k + 1, p, P, t => P.1.attach.biUnion (fun C => flatten k p C.1 (t C))

/-! ### Linearized presheaf `F_R 𝒮` and relative Čech cohomology `Ȟ¹(M, (F_R 𝒮)_{C̃₀})` -/

section CechCohomology

variable (R : Type) [CommRing R]

/-- Free `R`-module `F_R(𝒮(U))` on the finite set of possible local sections `em.S U`. -/
abbrev FreeMod (sc : MeasScenario) (em : EmpiricalModel sc) (U : Finset sc.X) : Type :=
  {s : Section sc U // s ∈ em.S U} → R

/-- Canonical basis element `[s] ∈ F_R(𝒮(U))`. -/
def basis {sc : MeasScenario} {em : EmpiricalModel sc} {U : Finset sc.X}
    (s : {s : Section sc U // s ∈ em.S U}) : FreeMod R sc em U :=
  fun t => if t = s then 1 else 0

/-- Functorial `R`-linear restriction map `F_R(ρ_U^V) : F_R(𝒮(V)) →ₗ[R] F_R(𝒮(U))`. -/
def resMap (sc : MeasScenario) (em : EmpiricalModel sc) {U V : Finset sc.X} (h : U ⊆ V) :
    FreeMod R sc em V →ₗ[R] FreeMod R sc em U where
  toFun f u := ∑ v : {v : Section sc V // v ∈ em.S V},
    if restrictSec h v.1 = u.1 then f v else 0
  map_add' f g := by
    funext u
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  map_smul' r f := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp

/-- Canonical identification `F_R(𝒮^{(1)}({C})) ≃ F_R(𝒮(C))` (Carù Remark 4.3). -/
def singletonEquivFreeMod (sc : MeasScenario) (em : EmpiricalModel sc) (C : Ctx sc) :
    FreeMod R sc em C.1 →ₗ[R] FreeMod R (jointScenario sc) (jointModel sc em) {C} where
  toFun f t :=
    f ⟨t.1 ⟨C, Finset.mem_singleton_self C⟩,
       ((mem_jointModel_S sc em {C} t.1).mp t.2).1 ⟨C, Finset.mem_singleton_self C⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Ordered 1-simplices of the nerve `N(M)¹`. -/
abbrev Nerve1 (sc : MeasScenario) : Type :=
  {p : Ctx sc × Ctx sc // (p.1.1 ∩ p.2.1).Nonempty}

/-- Ordered 2-simplices of the nerve `N(M)²`. -/
abbrev Nerve2 (sc : MeasScenario) : Type :=
  {t : Ctx sc × Ctx sc × Ctx sc // (t.1.1 ∩ t.2.1.1 ∩ t.2.2.1).Nonempty}

/-- Čech 0-cochains `C⁰(M, F_R 𝒮)`. -/
abbrev CechC0 (sc : MeasScenario) (em : EmpiricalModel sc) : Type :=
  (C : Ctx sc) → FreeMod R sc em C.1

/-- Čech 1-cochains `C¹(M, F_R 𝒮)`. -/
abbrev CechC1 (sc : MeasScenario) (em : EmpiricalModel sc) : Type :=
  (e : Nerve1 sc) → FreeMod R sc em (e.1.1.1 ∩ e.1.2.1)

/-- Čech 2-cochains `C²(M, F_R 𝒮)`. -/
abbrev CechC2 (sc : MeasScenario) (em : EmpiricalModel sc) : Type :=
  (τ : Nerve2 sc) → FreeMod R sc em (τ.1.1.1 ∩ τ.1.2.1.1 ∩ τ.1.2.2.1)

/-- Čech coboundary `δ⁰ : C⁰(M, F_R 𝒮) →ₗ[R] C¹(M, F_R 𝒮)`. -/
def delta0 (sc : MeasScenario) (em : EmpiricalModel sc) :
    CechC0 R sc em →ₗ[R] CechC1 R sc em where
  toFun ω e :=
    resMap R sc em Finset.inter_subset_right (ω e.1.2) -
    resMap R sc em Finset.inter_subset_left (ω e.1.1)
  map_add' ω₁ ω₂ := by
    funext e
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' r ω := by
    funext e
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sub]

/-- Čech coboundary `δ¹ : C¹(M, F_R 𝒮) →ₗ[R] C²(M, F_R 𝒮)`. -/
def delta1 (sc : MeasScenario) (em : EmpiricalModel sc) :
    CechC1 R sc em →ₗ[R] CechC2 R sc em where
  toFun η τ :=
    let C₀ := τ.1.1
    let C₁ := τ.1.2.1
    let C₂ := τ.1.2.2
    have h12 : (C₁.1 ∩ C₂.1).Nonempty := τ.2.mono (by
      intro x hx
      rw [Finset.mem_inter] at hx ⊢
      exact ⟨(Finset.mem_inter.mp hx.1).2, hx.2⟩)
    have h02 : (C₀.1 ∩ C₂.1).Nonempty := τ.2.mono (by
      intro x hx
      rw [Finset.mem_inter] at hx ⊢
      exact ⟨(Finset.mem_inter.mp hx.1).1, hx.2⟩)
    have h01 : (C₀.1 ∩ C₁.1).Nonempty := τ.2.mono Finset.inter_subset_left
    have sub12 : C₀.1 ∩ C₁.1 ∩ C₂.1 ⊆ C₁.1 ∩ C₂.1 := by
      intro x hx; rw [Finset.mem_inter] at hx ⊢
      exact ⟨(Finset.mem_inter.mp hx.1).2, hx.2⟩
    have sub02 : C₀.1 ∩ C₁.1 ∩ C₂.1 ⊆ C₀.1 ∩ C₂.1 := by
      intro x hx; rw [Finset.mem_inter] at hx ⊢
      exact ⟨(Finset.mem_inter.mp hx.1).1, hx.2⟩
    resMap R sc em sub12 (η ⟨(C₁, C₂), h12⟩) -
    resMap R sc em sub02 (η ⟨(C₀, C₂), h02⟩) +
    resMap R sc em Finset.inter_subset_left (η ⟨(C₀, C₁), h01⟩)
  map_add' η₁ η₂ := by
    funext τ
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' r η := by
    funext τ
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add, smul_sub]

private lemma resMap_apply {sc : MeasScenario} {em : EmpiricalModel sc}
    {U V : Finset sc.X} (h : U ⊆ V) (f : FreeMod R sc em V)
    (u : {u : Section sc U // u ∈ em.S U}) :
    resMap R sc em h f u = ∑ v : {v : Section sc V // v ∈ em.S V},
      if restrictSec h v.1 = u.1 then f v else 0 := rfl

private lemma resMap_comp {sc : MeasScenario} {em : EmpiricalModel sc}
    {U V W : Finset sc.X} (hUV : U ⊆ V) (hVW : V ⊆ W) (f : FreeMod R sc em W) :
    resMap R sc em hUV (resMap R sc em hVW f) = resMap R sc em (hUV.trans hVW) f := by
  funext u
  rw [resMap_apply, resMap_apply]
  trans ∑ v : {v : Section sc V // v ∈ em.S V},
        ∑ w : {w : Section sc W // w ∈ em.S W},
          if restrictSec hUV v.1 = u.1 then
            (if restrictSec hVW w.1 = v.1 then f w else 0)
          else 0
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [resMap_apply]
    split_ifs <;> simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hwV : restrictSec hVW w.1 ∈ em.S V := em.presheaf hVW w.1 w.2
    rw [Finset.sum_eq_single ⟨restrictSec hVW w.1, hwV⟩]
    · simp only [↓reduceIte]; rfl
    · intro v _ hv
      have hne : restrictSec hVW w.1 ≠ v.1 := fun h => hv (Subtype.ext h.symm)
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma delta1_delta0 (sc : MeasScenario) (em : EmpiricalModel sc)
    (ω : CechC0 R sc em) : delta1 R sc em (delta0 R sc em ω) = 0 := by
  funext τ
  dsimp [delta1, delta0]
  simp only [map_sub, resMap_comp]
  abel

/-- Relative 0-cochains `C⁰(M, (F_R 𝒮)_{C̃₀})`: 0-cochains vanishing upon restriction to `C₀`. -/
def RelC0 (sc : MeasScenario) (em : EmpiricalModel sc) (C₀ : Ctx sc) :
    Submodule R (CechC0 R sc em) where
  carrier := {ω | ∀ C : Ctx sc,
    resMap R sc em (U := C.1 ∩ C₀.1) (V := C.1) Finset.inter_subset_left (ω C) = 0}
  add_mem' h₁ h₂ C := by simp only [Pi.add_apply, map_add, h₁ C, h₂ C, add_zero]
  zero_mem' C := by simp only [Pi.zero_apply, map_zero]
  smul_mem' r _ h C := by simp only [Pi.smul_apply, map_smul, h C, smul_zero]

/-- Relative 1-cochains `C¹(M, (F_R 𝒮)_{C̃₀})`: 1-cochains vanishing upon restriction to `C₀`. -/
def RelC1 (sc : MeasScenario) (em : EmpiricalModel sc) (C₀ : Ctx sc) :
    Submodule R (CechC1 R sc em) where
  carrier := {η | ∀ e : Nerve1 sc,
    resMap R sc em (U := (e.1.1.1 ∩ e.1.2.1) ∩ C₀.1) (V := e.1.1.1 ∩ e.1.2.1)
      Finset.inter_subset_left (η e) = 0}
  add_mem' h₁ h₂ e := by simp only [Pi.add_apply, map_add, h₁ e, h₂ e, add_zero]
  zero_mem' e := by simp only [Pi.zero_apply, map_zero]
  smul_mem' r _ h e := by simp only [Pi.smul_apply, map_smul, h e, smul_zero]

/-- Relative 1-cocycles `Z¹(M, (F_R 𝒮)_{C̃₀})`. -/
def RelZ1 (sc : MeasScenario) (em : EmpiricalModel sc) (C₀ : Ctx sc) :
    Submodule R (CechC1 R sc em) :=
  RelC1 R sc em C₀ ⊓ LinearMap.ker (delta1 R sc em)

/-- Relative 1-coboundaries `B¹(M, (F_R 𝒮)_{C̃₀}) ⊆ Z¹(M, (F_R 𝒮)_{C̃₀})`. -/
def RelB1 (sc : MeasScenario) (em : EmpiricalModel sc) (C₀ : Ctx sc) :
    Submodule R (RelZ1 R sc em C₀) where
  carrier := {z | ∃ ω ∈ RelC0 R sc em C₀, delta0 R sc em ω = z.1}
  add_mem' := by
    rintro _ _ ⟨ω₁, h₁, e₁⟩ ⟨ω₂, h₂, e₂⟩
    exact ⟨ω₁ + ω₂, (RelC0 R sc em C₀).add_mem h₁ h₂, by rw [map_add, e₁, e₂]; rfl⟩
  zero_mem' := ⟨0, (RelC0 R sc em C₀).zero_mem, map_zero _⟩
  smul_mem' := by
    rintro r _ ⟨ω, h, e⟩
    exact ⟨r • ω, (RelC0 R sc em C₀).smul_mem r h, by rw [map_smul, e]; rfl⟩

/-- Relative first Čech cohomology group `Ȟ¹(M, (F_R 𝒮)_{C̃₀}) = Z¹ / B¹`. -/
abbrev RelH1 (sc : MeasScenario) (em : EmpiricalModel sc) (C₀ : Ctx sc) : Type :=
  RelZ1 R sc em C₀ ⧸ RelB1 R sc em C₀

private lemma exists_lift_to_C0 (sc : MeasScenario) (em : EmpiricalModel sc)
    (C₀ : Ctx sc) (r₀ : FreeMod R sc em C₀.1) :
    ∃ ω : CechC0 R sc em, ∀ C : Ctx sc,
      resMap R sc em (U := C.1 ∩ C₀.1) (V := C.1) Finset.inter_subset_left (ω C) =
      resMap R sc em (U := C.1 ∩ C₀.1) (V := C₀.1) Finset.inter_subset_right r₀ := by
  have hsurj : ∀ (C : Ctx sc) (u : {u : Section sc (C.1 ∩ C₀.1) // u ∈ em.S (C.1 ∩ C₀.1)}),
      ∃ v : {v : Section sc C.1 // v ∈ em.S C.1},
        restrictSec Finset.inter_subset_left v.1 = u.1 := by
    intro C u
    obtain ⟨v, hv, hres⟩ := em.flasque C.1 C.2 Finset.inter_subset_left (Finset.Subset.refl _) u.1 u.2
    exact ⟨⟨v, hv⟩, hres⟩
  let σ : (C : Ctx sc) → {u : Section sc (C.1 ∩ C₀.1) // u ∈ em.S (C.1 ∩ C₀.1)} →
      {v : Section sc C.1 // v ∈ em.S C.1} :=
    fun C u => Classical.choose (hsurj C u)
  have hσ : ∀ C u, restrictSec Finset.inter_subset_left (σ C u).1 = u.1 :=
    fun C u => Classical.choose_spec (hsurj C u)
  refine ⟨fun C => ∑ u : {u : Section sc (C.1 ∩ C₀.1) // u ∈ em.S (C.1 ∩ C₀.1)},
      (resMap R sc em Finset.inter_subset_right r₀ u) • basis R (σ C u), ?_⟩
  intro C
  rw [map_sum]
  funext w
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single w]
  · have hbasis : resMap R sc em Finset.inter_subset_left (basis R (σ C w)) w = 1 := by
      rw [resMap_apply, Finset.sum_eq_single (σ C w)]
      · simp [basis, hσ C w]
      · intro v _ hv; simp [basis, hv]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [hbasis, mul_one]
  · intro u _ hu
    have hbasis : resMap R sc em Finset.inter_subset_left (basis R (σ C u)) w = 0 := by
      rw [resMap_apply, Finset.sum_eq_single (σ C u)]
      · have hne : u.1 ≠ w.1 := fun h => hu (Subtype.ext h)
        simp [hσ C u, hne]
      · intro v _ hv; simp [basis, hv]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [hbasis, mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Connecting homomorphism `γ_{C₀} : F_R(𝒮(C₀)) → Ȟ¹(M, (F_R 𝒮)_{C̃₀})` arising from the snake
lemma on `0 → (F_R 𝒮)_{C̃₀} → F_R 𝒮 → (F_R 𝒮)|_{C₀} → 0` (Abramsky–Mansfield–Barbosa 2012;
Carù `arXiv:1807.04203`, §2.2). -/
noncomputable def gammaObs (sc : MeasScenario) (em : EmpiricalModel sc)
    (C₀ : Ctx sc) (r₀ : FreeMod R sc em C₀.1) : RelH1 R sc em C₀ :=
  let ω := Classical.choose (exists_lift_to_C0 R sc em C₀ r₀)
  have hω := Classical.choose_spec (exists_lift_to_C0 R sc em C₀ r₀)
  Submodule.Quotient.mk ⟨delta0 R sc em ω, by
    refine ⟨?_, ?_⟩
    · intro e
      dsimp [delta0]
      rw [map_sub, resMap_comp, resMap_comp]
      have sub1 : (e.1.1.1 ∩ e.1.2.1) ∩ C₀.1 ⊆ e.1.1.1 ∩ C₀.1 := by
        intro x hx; rw [Finset.mem_inter] at hx ⊢
        exact ⟨(Finset.mem_inter.mp hx.1).1, hx.2⟩
      have sub2 : (e.1.1.1 ∩ e.1.2.1) ∩ C₀.1 ⊆ e.1.2.1 ∩ C₀.1 := by
        intro x hx; rw [Finset.mem_inter] at hx ⊢
        exact ⟨(Finset.mem_inter.mp hx.1).2, hx.2⟩
      have h1 : resMap R sc em (Finset.inter_subset_left.trans Finset.inter_subset_left) (ω e.1.1) =
          resMap R sc em sub1 (resMap R sc em Finset.inter_subset_left (ω e.1.1)) :=
        (resMap_comp R sub1 Finset.inter_subset_left (ω e.1.1)).symm
      have h2 : resMap R sc em (Finset.inter_subset_left.trans Finset.inter_subset_right) (ω e.1.2) =
          resMap R sc em sub2 (resMap R sc em Finset.inter_subset_left (ω e.1.2)) :=
        (resMap_comp R sub2 Finset.inter_subset_left (ω e.1.2)).symm
      rw [h1, h2, hω e.1.1, hω e.1.2, resMap_comp, resMap_comp, sub_self]
    · exact LinearMap.mem_ker.mpr (delta1_delta0 R sc em ω)⟩

/-- Cohomological logical contextuality `CLC_R(𝒮, s₀)`: `γ_{C₀}([s₀]) ≠ 0` in
`Ȟ¹(M, (F_R 𝒮)_{C̃₀})`. -/
def IsCLC (sc : MeasScenario) (em : EmpiricalModel sc)
    (C₀ : Ctx sc) (s₀ : Section sc C₀.1) (hs₀ : s₀ ∈ em.S C₀.1) : Prop :=
  gammaObs R sc em C₀ (basis R ⟨s₀, hs₀⟩) ≠ 0

/-- Cohomological strong contextuality `CSC_R(𝒮)`: `CLC_R(𝒮, s)` for every local section `s`. -/
def IsCSC (sc : MeasScenario) (em : EmpiricalModel sc) : Prop :=
  ∀ (C₀ : Ctx sc) (s₀ : Section sc C₀.1) (hs₀ : s₀ ∈ em.S C₀.1),
    IsCLC R sc em C₀ s₀ hs₀

/-- `k`-th iterated cohomological logical contextuality `CLC_R^{(k)}(𝒮, s₀)`
(Carù Definition 7.1): `CLC_R(𝒮^{(k)}, t)` for every section `t` at depth `k` with
`(C₀, s₀) ∈ flatten t`. -/
def IsCLCk (k : ℕ) (sc : MeasScenario) (em : EmpiricalModel sc)
    (C₀ : Ctx sc) (s₀ : Section sc C₀.1) : Prop :=
  ∀ (P : Ctx (iterJoint k ⟨sc, em⟩).1)
    (t : Section (iterJoint k ⟨sc, em⟩).1 P.1)
    (ht : t ∈ (iterJoint k ⟨sc, em⟩).2.S P.1),
    (⟨C₀, s₀⟩ : LocalSec sc) ∈ flatten k ⟨sc, em⟩ P t →
    IsCLC R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2 P t ht


end CechCohomology

/-! ### Intersection graph, induced pure-basis locus, and separation witnesses -/

/-- The intersection graph `I(M)` on `Ctx sc`: distinct maximal contexts are adjacent iff
their underlying measurement subsets overlap. -/
def intersectionGraph (sc : MeasScenario) : SimpleGraph (Ctx sc) where
  Adj C₁ C₂ := C₁ ≠ C₂ ∧ (C₁.1 ∩ C₂.1).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The induced subgraph of `I(M)` on a subset `U ⊆ Ctx sc`. -/
def inducedIntersectionGraph (sc : MeasScenario) (U : Finset (Ctx sc)) :
    SimpleGraph {C : Ctx sc // C ∈ U} where
  Adj C₁ C₂ := C₁.1 ≠ C₂.1 ∧ (C₁.1.1 ∩ C₂.1.1).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A local section `(C₀, s₀)` admits a depth-0 non-path pure-basis cocycle witness over `R`
if there exist a Čech 0-cocycle `F` with `F C₀ = basis R ⟨s₀, hs₀⟩` and a subset `U ⊆ Ctx sc`
containing `C₀` on which `F` takes pure basis values, such that the induced intersection
graph `I(M)[U]` is connected and is not a path (i.e., contains a vertex of degree ≥ 3 or a
cycle). -/
def HasDepth0PureNonPathWitness (R : Type) [CommRing R]
    (sc : MeasScenario) (em : EmpiricalModel sc)
    (C₀ : Ctx sc) (s₀ : Section sc C₀.1) (hs₀ : s₀ ∈ em.S C₀.1) : Prop :=
  ∃ (F : CechC0 R sc em) (U : Finset (Ctx sc)),
    delta0 R sc em F = 0 ∧
    F C₀ = basis R ⟨s₀, hs₀⟩ ∧
    C₀ ∈ U ∧
    (∀ C ∈ U, ∃ (t : Section sc C.1) (ht : t ∈ em.S C.1), F C = basis R ⟨t, ht⟩) ∧
    (inducedIntersectionGraph sc U).Connected ∧
    ((∃ v w₁ w₂ w₃ : {C : Ctx sc // C ∈ U},
        w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
        (inducedIntersectionGraph sc U).Adj v w₁ ∧
        (inducedIntersectionGraph sc U).Adj v w₂ ∧
        (inducedIntersectionGraph sc U).Adj v w₃) ∨
      ¬ (inducedIntersectionGraph sc U).IsAcyclic)

/-! ### Explicit 4-context `K₄ - e` intersection-graph separation pair -/

def k4eIncA : Finset (Fin 5) := {0, 1}
def k4eIncB : Finset (Fin 5) := {1, 2, 3}
def k4eIncC : Finset (Fin 5) := {0, 2, 4}
def k4eIncD : Finset (Fin 5) := {3, 4}

def k4eIncM : Finset (Finset (Fin 5)) := {k4eIncA, k4eIncB, k4eIncC, k4eIncD}

/-- 4-context hypergraph `M₁ = {{0,1}, {1,2,3}, {0,2,4}, {3,4}}` on `Fin 5`, whose
intersection graph is the 4-vertex, 5-edge diamond `K₄ - e` (missing `{A, D}`), and which
admits a strongly contextual `Fin 3` model escaping iterated Čech cohomology at every depth. -/
def k4MinusEIncompleteScenario (O : Fin 5 → Type)
    [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)] : MeasScenario where
  X := Fin 5
  M := k4eIncM
  O := O
  nonempty_cover := ⟨k4eIncA, by decide⟩
  nonempty_ctx := by decide
  antichain := by decide
  covers := by decide
  connected := by
    intro A hA B hB
    have stepAB : (fun U V : Finset (Fin 5) => U ∈ k4eIncM ∧ V ∈ k4eIncM ∧ (U ∩ V).Nonempty)
        k4eIncA k4eIncB := by decide
    have stepBC : (fun U V : Finset (Fin 5) => U ∈ k4eIncM ∧ V ∈ k4eIncM ∧ (U ∩ V).Nonempty)
        k4eIncB k4eIncC := by decide
    have stepBD : (fun U V : Finset (Fin 5) => U ∈ k4eIncM ∧ V ∈ k4eIncM ∧ (U ∩ V).Nonempty)
        k4eIncB k4eIncD := by decide
    have stepBA : (fun U V : Finset (Fin 5) => U ∈ k4eIncM ∧ V ∈ k4eIncM ∧ (U ∩ V).Nonempty)
        k4eIncB k4eIncA := by decide
    have stepCB : (fun U V : Finset (Fin 5) => U ∈ k4eIncM ∧ V ∈ k4eIncM ∧ (U ∩ V).Nonempty)
        k4eIncC k4eIncB := by decide
    have stepDB : (fun U V : Finset (Fin 5) => U ∈ k4eIncM ∧ V ∈ k4eIncM ∧ (U ∩ V).Nonempty)
        k4eIncD k4eIncB := by decide
    have toB : ∀ U ∈ k4eIncM,
        Relation.ReflTransGen (fun P Q => P ∈ k4eIncM ∧ Q ∈ k4eIncM ∧ (P ∩ Q).Nonempty) U k4eIncB := by
      intro U hU
      simp only [k4eIncM, Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.single stepAB
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single stepCB
      · exact Relation.ReflTransGen.single stepDB
    have fromB : ∀ U ∈ k4eIncM,
        Relation.ReflTransGen (fun P Q => P ∈ k4eIncM ∧ Q ∈ k4eIncM ∧ (P ∩ Q).Nonempty) k4eIncB U := by
      intro U hU
      simp only [k4eIncM, Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.single stepBA
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single stepBC
      · exact Relation.ReflTransGen.single stepBD
    exact (toB A hA).trans (fromB B hB)

def k4eAcyA : Finset (Fin 6) := {0, 5}
def k4eAcyB : Finset (Fin 6) := {0, 1, 2}
def k4eAcyC : Finset (Fin 6) := {0, 1, 3}
def k4eAcyD : Finset (Fin 6) := {1, 4}

def k4eAcyM : Finset (Finset (Fin 6)) := {k4eAcyA, k4eAcyB, k4eAcyC, k4eAcyD}

/-- 4-context hypergraph `M₂ = {{0,5}, {0,1,2}, {0,1,3}, {1,4}}` on `Fin 6`, whose
intersection graph is also `K₄ - e` (isomorphic to `I(M₁)`), yet which is Graham-acyclic
and universally complete at depth `0` for all finite outcome spaces and empirical models. -/
def k4MinusEAcyclicScenario (O : Fin 6 → Type)
    [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)] : MeasScenario where
  X := Fin 6
  M := k4eAcyM
  O := O
  nonempty_cover := ⟨k4eAcyA, by decide⟩
  nonempty_ctx := by decide
  antichain := by decide
  covers := by decide
  connected := by
    intro A hA B hB
    have stepAB : (fun U V : Finset (Fin 6) => U ∈ k4eAcyM ∧ V ∈ k4eAcyM ∧ (U ∩ V).Nonempty)
        k4eAcyA k4eAcyB := by decide
    have stepBC : (fun U V : Finset (Fin 6) => U ∈ k4eAcyM ∧ V ∈ k4eAcyM ∧ (U ∩ V).Nonempty)
        k4eAcyB k4eAcyC := by decide
    have stepBD : (fun U V : Finset (Fin 6) => U ∈ k4eAcyM ∧ V ∈ k4eAcyM ∧ (U ∩ V).Nonempty)
        k4eAcyB k4eAcyD := by decide
    have stepBA : (fun U V : Finset (Fin 6) => U ∈ k4eAcyM ∧ V ∈ k4eAcyM ∧ (U ∩ V).Nonempty)
        k4eAcyB k4eAcyA := by decide
    have stepCB : (fun U V : Finset (Fin 6) => U ∈ k4eAcyM ∧ V ∈ k4eAcyM ∧ (U ∩ V).Nonempty)
        k4eAcyC k4eAcyB := by decide
    have stepDB : (fun U V : Finset (Fin 6) => U ∈ k4eAcyM ∧ V ∈ k4eAcyM ∧ (U ∩ V).Nonempty)
        k4eAcyD k4eAcyB := by decide
    have toB : ∀ U ∈ k4eAcyM,
        Relation.ReflTransGen (fun P Q => P ∈ k4eAcyM ∧ Q ∈ k4eAcyM ∧ (P ∩ Q).Nonempty) U k4eAcyB := by
      intro U hU
      simp only [k4eAcyM, Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.single stepAB
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single stepCB
      · exact Relation.ReflTransGen.single stepDB
    have fromB : ∀ U ∈ k4eAcyM,
        Relation.ReflTransGen (fun P Q => P ∈ k4eAcyM ∧ Q ∈ k4eAcyM ∧ (P ∩ Q).Nonempty) k4eAcyB U := by
      intro U hU
      simp only [k4eAcyM, Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.single stepBA
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single stepBC
      · exact Relation.ReflTransGen.single stepBD
    exact (toB A hA).trans (fromB B hB)

/-! ### Top-level 4-part theorem statement -/

/-- Complete four-part theorem on iterated Čech cohomology stabilization and site separation:
1. Universal monotonicity (generalizing Carù Prop. 8.3), finite stabilization at depth `|M| - 1`,
   and exact depth-0 pure-locus characterization (`HasDepth0PureNonPathWitness`) for all finite
   connected measurement covers, logically contextual sections, and nontrivial commutative rings.
2. Unconditional monotonicity and finite stabilization at depth `|M| - 1` for strong
   cohomological contextuality (`IsCSC`) across all finite connected covers and nontrivial rings.
3. Exact tightness of depth `|M| - 1` for every `m ≥ 3` (surviving at `m - 2`, detected at `m - 1`).
4. Identical-intersection-graph completeness separation: `k4MinusEIncompleteScenario` and
   `k4MinusEAcyclicScenario` have isomorphic intersection graphs (`K₄ - e`), yet the latter is
   universally complete at depth `0` while the former admits a strongly contextual `Fin 3` model
   escaping detection at every depth `k ≥ 0` over every nontrivial commutative ring `R`. -/
def statement : Prop :=
  -- Part 1: Monotonicity, finite stabilization at |M| - 1, and depth-0 pure-locus characterization.
  (∀ (R : Type) [CommRing R] [Nontrivial R]
     (sc : MeasScenario) (em : EmpiricalModel sc)
     (C₀ : Ctx sc) (s₀ : Section sc C₀.1) (hs₀ : s₀ ∈ em.S C₀.1),
     (∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → IsCLCk R k₁ sc em C₀ s₀ → IsCLCk R k₂ sc em C₀ s₀) ∧
     (IsLC sc em C₀ s₀ →
       ((∃ k : ℕ, IsCLCk R k sc em C₀ s₀) ↔
         IsCLCk R (sc.M.card - 1) sc em C₀ s₀) ∧
       ((∀ k : ℕ, ¬ IsCLCk R k sc em C₀ s₀) ↔
         HasDepth0PureNonPathWitness R sc em C₀ s₀ hs₀))) ∧
  -- Part 2: Unconditional monotonicity and finite stabilization at |M| - 1 for strong contextuality.
  (∀ (R : Type) [CommRing R] [Nontrivial R]
     (sc : MeasScenario) (em : EmpiricalModel sc),
     (∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
       IsCSC R (iterJoint k₁ ⟨sc, em⟩).1 (iterJoint k₁ ⟨sc, em⟩).2 →
       IsCSC R (iterJoint k₂ ⟨sc, em⟩).1 (iterJoint k₂ ⟨sc, em⟩).2) ∧
     ((∃ k : ℕ, IsCSC R (iterJoint k ⟨sc, em⟩).1 (iterJoint k ⟨sc, em⟩).2) ↔
       IsCSC R (iterJoint (sc.M.card - 1) ⟨sc, em⟩).1 (iterJoint (sc.M.card - 1) ⟨sc, em⟩).2)) ∧
  -- Part 3: Exact tightness of |M| - 1 for every m ≥ 3.
  (∀ m : ℕ, 3 ≤ m →
     ∃ (sc : MeasScenario) (em : EmpiricalModel sc)
       (C₀ : Ctx sc) (s₀ : Section sc C₀.1),
       sc.M.card = m ∧ s₀ ∈ em.S C₀.1 ∧ IsSC sc em ∧
       ∀ (R : Type) [CommRing R] [Nontrivial R],
         ¬ IsCLCk R (m - 2) sc em C₀ s₀ ∧
         IsCLCk R (m - 1) sc em C₀ s₀ ∧
         ¬ IsCSC R (iterJoint (m - 2) ⟨sc, em⟩).1 (iterJoint (m - 2) ⟨sc, em⟩).2 ∧
         IsCSC R (iterJoint (m - 1) ⟨sc, em⟩).1 (iterJoint (m - 1) ⟨sc, em⟩).2) ∧
  -- Part 4: Identical-intersection-graph completeness separation on K₄ - e.
  ((∀ (O₁ : Fin 5 → Type) (O₂ : Fin 6 → Type)
      [∀ x, Fintype (O₁ x)] [∀ x, DecidableEq (O₁ x)]
      [∀ x, Fintype (O₂ x)] [∀ x, DecidableEq (O₂ x)],
      Nonempty (intersectionGraph (k4MinusEIncompleteScenario O₁) ≃g
                intersectionGraph (k4MinusEAcyclicScenario O₂))) ∧
   (∀ (O : Fin 6 → Type) [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)]
      (em : EmpiricalModel (k4MinusEAcyclicScenario O))
      (R : Type) [CommRing R] [Nontrivial R],
      (∀ (C₀ : Ctx (k4MinusEAcyclicScenario O))
         (s₀ : Section (k4MinusEAcyclicScenario O) C₀.1),
         s₀ ∈ em.S C₀.1 →
         (IsLC (k4MinusEAcyclicScenario O) em C₀ s₀ ↔
           IsCLCk R 0 (k4MinusEAcyclicScenario O) em C₀ s₀)) ∧
      (IsSC (k4MinusEAcyclicScenario O) em ↔
        IsCSC R (k4MinusEAcyclicScenario O) em)) ∧
   (∃ (em : EmpiricalModel (k4MinusEIncompleteScenario (fun _ => Fin 3)))
      (C₀ : Ctx (k4MinusEIncompleteScenario (fun _ => Fin 3)))
      (s₀ : Section (k4MinusEIncompleteScenario (fun _ => Fin 3)) C₀.1),
      s₀ ∈ em.S C₀.1 ∧
      IsSC (k4MinusEIncompleteScenario (fun _ => Fin 3)) em ∧
      ∀ (R : Type) [CommRing R] [Nontrivial R] (k : ℕ),
        ¬ IsCLCk R k (k4MinusEIncompleteScenario (fun _ => Fin 3)) em C₀ s₀ ∧
        ¬ IsCSC R (iterJoint k ⟨k4MinusEIncompleteScenario (fun _ => Fin 3), em⟩).1
                  (iterJoint k ⟨k4MinusEIncompleteScenario (fun _ => Fin 3), em⟩).2))

end CechCohomologyStabilization
```

[Automated scope and significance audit](../../formal/reviews/cech-cohomology-stabilization.json)

<!-- END LEAN CLAIM -->
