# Cohomological descent, cyclic completeness, and site classification for iterated Čech contextuality

Consider four measurements $\{0, 1, 2, 3\}$ with outcomes in $\mathrm{Fin}\,3$, arranged on the 4-vertex, 5-edge diamond graph $K_4 - e$ (missing the single edge $\{2, 3\}$). Every pair along the four edges $\{0,1\}, \{0,2\}, \{0,3\}, \{1,3\}$ reports **equal** outcomes ($x_i = x_j$), while the fifth edge $e^* = \{1, 2\}$ reports **distinct** outcomes ($x_1 \ne x_2$). No global assignment can satisfy all five edges simultaneously: traversing $1\text{-}0\text{-}2$ forces $x_1 = x_0 = x_2$, contradicting $x_1 \ne x_2$ on $\{1, 2\}$, so the model is strongly contextual (`IsSC`). Moreover, every single local section already fails to extend on a **chordless cyclic subcover** (`HasCCP`, Carù Definition 8.1): sections on $\{0, 1\}, \{0, 2\}, \{1, 2\}$ fail on the 3-cycle $\{\{0, 1\}, \{0, 2\}, \{1, 2\}\}$, and sections on $\{0, 3\}, \{1, 3\}$ fail on the chordless 4-cycle $\{\{0, 3\}, \{1, 3\}, \{1, 2\}, \{0, 2\}\}$. Yet for **every** nontrivial commutative ring $R$, the Čech 0-cocycle $F \in Z^0(\mathcal{M}, F_R \mathcal{S})$ that assigns the pure basis element $[(0, 0)]$ to every equality edge and the signed combination $[(0, 1)] + [(2, 0)] - [(2, 1)]$ to $e^* = \{1, 2\}$ restricts to $[0]$ on every singleton overlap (at vertex $1$, $[(0)] + [(2)] - [(2)] = [(0)]$; at vertex $2$, $[(1)] + [(0)] - [(1)] = [(0)]$). Because the three equality edges $\{0, 1\}, \{0, 2\}, \{0, 3\}$ all share vertex $0$ and therefore form a triangle $K_3$ in the intersection graph $I(\mathcal{M})$, our categorical 0-cocycle lifting theorem lifts $F$ through **every** iterated joint-model cover $\mathcal{M}^{(k)}$ ($k \ge 0$) while preserving pure basis elements on a triangle containing $\{0, 1\}$ at every depth $k$. Consequently, the single fixed logically contextual section $(C_0, s_0) = (\{0, 1\}, (0, 0))$ satisfies $\neg \mathrm{CLC}_R^{(k)}(\mathcal{S}, s_0)$ and $\neg \mathrm{CSC}_R(\mathcal{S}^{(k)})$ for **all** $k \in \mathbb{N}$ and **every** nontrivial commutative ring $R$.

This example simultaneously refutes three preprint/thesis claims of Giovanni Carù ([`arXiv:1807.04203`](https://arxiv.org/abs/1807.04203), 2018; Oxford DPhil thesis, 2019): Proposition 8.2 (thesis IV.34; whose proof assumes that $\mathrm{CLC}^{(n-1)}$ transfers from a cyclic subcover $\mathcal{D} \subseteq \mathcal{M}$ to the full cover $\mathcal{M}$ — note that Proposition 8.3 is the separate, valid monotonicity result), Theorem 8.4 (thesis IV.36; completeness under the Cyclic Contextuality Property `CCP`), and Conjecture 9.1 (thesis IV.41; universal completeness of iterated Čech cohomology on arbitrary measurement scenarios). Alongside this refutation, we prove **all** positive and negative directions of the complete 5-part theorem (`CechCohomologyDescent.statement`) in pure-kernel Lean 4.36.0 over **every** nontrivial commutative ring $R$:

1. **Universal ring-independent completeness on cyclic covers (Part 1):** Generalizing Carù Theorem 7.7 (thesis IV.32) from $R = \mathbb{Z}/2\mathbb{Z}$ to **every** nontrivial commutative ring $R$, for any finite connected measurement scenario $\mathcal{M}$ whose intersection graph $I(\mathcal{M})$ is a chordless cycle of length $m \ge 3$ and any possibilistic empirical model $\mathcal{S}$,
   $$\forall C_0 \in \mathcal{M},\; s_0 \in \mathcal{S}(C_0),\quad \mathrm{LC}(\mathcal{S}, s_0) \iff \mathrm{CLC}_R^{(m-1)}(\mathcal{S}, s_0),$$
   and $\mathrm{SC}(\mathcal{S}) \iff \mathrm{CSC}_R(\mathcal{S}^{(m-1)})$. A 3-line functoriality lemma (`one_partial_standard`) replaces Carù's $\mathbb{Z}/2\mathbb{Z}$-specific `No-Z` parity argument uniformly across all nontrivial commutative rings.
2. **Categorical 0-cocycle lifting (Part 2):** For every commutative ring $R$ and every empirical model $\mathcal{S}$, every Čech 0-cocycle $F \in Z^0(\mathcal{M}, F_R \mathcal{S})$ lifts to a 0-cocycle $F_1 \in Z^0(\mathcal{M}^{(1)}, F_R \mathcal{S}^{(1)})$ via a division-free fiberwise pivot (rank-$\le 2$) coupling (`part2_cocycle_lift`) that projects back to $F$ on every endpoint and **preserves pure basis elements** whenever both endpoints of a joint pair carry pure basis elements. In particular, any triangle $K_3$ in $I(\mathcal{M})$ carrying pure basis elements of a 0-cocycle propagates a pure-basis triangle to all depths $k \ge 0$ (`triangle_all_depth_survival`).
3. **Simultaneous refutation on $K_4 - e$ (Part 3):** There exists an explicit empirical model $\mathcal{S}$ on `diamondScenario` ($K_4 - e$, 3 outcomes per measurement) and a fixed section $(C_0, s_0)$ satisfying `IsSC`, `HasCCP`, `IsLC`, and $\forall R\, [{\rm CommRing}\ R]\, [{\rm Nontrivial}\ R]\, \forall k \in \mathbb{N},\; \neg \mathrm{CSC}_R(\mathcal{S}^{(k)}) \wedge \neg \mathrm{CLC}_R^{(k)}(\mathcal{S}, s_0)$.
4. **Complete two-way site classification for all connected finite simple graphs (Part 4):** For **every** nontrivial commutative ring $R$, every $n \ge 2$, and every connected finite simple graph $G$ on $\mathrm{Fin}\,n$, universal iterated Čech completeness holds for all finite outcome spaces $O$ and all empirical models on `graphScenario G` — in either the local form ($\forall O, \mathcal{S},\; \exists k,\; \mathrm{LC} \leftrightarrow \mathrm{CLC}_R^{(k)}$) or the strong form ($\forall O, \mathcal{S},\; \exists k,\; \mathrm{SC} \leftrightarrow \mathrm{CSC}_R(\mathcal{S}^{(k)})$) — **if and only if** $G$ is a tree (`G.IsTree`, complete at $k = 0$) or a simple cycle (`IsSimpleCycle G`, complete at $k = |E(G)| - 1$).
5. **Higher-dimensional sharpness witness $\mathcal{M}_{\mathrm{paw}}$ (Part 5):** The 1-dimensional tree-or-cycle criterion does **not** extend verbatim to higher-dimensional hypergraph covers when applied to the intersection graph $I(\mathcal{M})$. On the 4-context hypergraph $\mathcal{M}_{\mathrm{paw}} = \{\{0,1,3\}, \{1,2\}, \{2,0\}, \{3,4\}\}$ over $\mathrm{Fin}\,5$, whose intersection graph $I(\mathcal{M}_{\mathrm{paw}})$ is the paw graph (neither acyclic nor cyclic, and admitting a strongly contextual model), iterated Čech cohomology is nevertheless complete at depth $k = 3$ over every nontrivial commutative ring $R$, every finite outcome assignment $O$, and every empirical model $\mathcal{S}$.

## Context, prior art, and attribution

This study sits at the intersection of Grothendieck-style Čech sheaf cohomology (Serre 1955; Grothendieck 1955) and the sheaf-theoretic framework of non-locality and contextuality introduced by Abramsky and Brandenburger (*New J. Phys.* 13, 113036, 2011) and its cohomological obstruction theory by Abramsky, Mansfield, and Barbosa (*EPTCS* 95, 2012; *J. Logic Comput.* 25, 2015), alongside Vorob'ev's acyclicity theorem (1962) for the tree/acyclic case.

The iterated joint-model cohomology hierarchy $\mathcal{S}^{(k)}$, $\mathrm{CLC}_R^{(k)}$, $\mathrm{CSC}_R(\mathcal{S}^{(k)})$, the Cyclic Contextuality Property (`CCP`, Definition 8.1), cyclic completeness over $R = \mathbb{Z}/2\mathbb{Z}$ (Theorem 7.7; thesis IV.32), the subcover transfer claim (Proposition 8.2; thesis IV.34), the `CCP` completeness claim (Theorem 8.4; thesis IV.36), and the universal completeness conjecture (Conjecture 9.1; thesis IV.41) are due to Giovanni Carù, *"Towards a complete cohomology invariant for non-locality and contextuality"* ([`arXiv:1807.04203`](https://arxiv.org/abs/1807.04203), 2018; also Oxford DPhil thesis, 2019).

*Attribution erratum:* Under the statement-first publication policy, the pinned specification [`Spec.lean`](../../formal/Publication/CechCohomologyDescent/Spec.lean) is preserved verbatim from commit `402dec56` and retains its original comment labels (`7.5`, `8.1`, `8.3`), which arose from counting `\begin{theorem}`/`\begin{proposition}` environments separately in `Article.tex` rather than under Carù's shared `[defn]` counter. The formal Lean statement and proof are unaffected; the exact rendered references are Theorem 7.7, Proposition 8.2, Theorem 8.4, and Conjecture 9.1 (Oxford thesis IV.32, IV.34, IV.36, IV.41).

Our key conceptual shift is categorical:
- Replacing Carù's $\mathbb{Z}/2\mathbb{Z}$-specific parity argument (`No-Z`) by applying the free $R$-module functor $F_R : \mathbf{Set} \to \mathbf{Mod}_R$ to the fiber-product definition of $\mathcal{S}^{(1)}(\{C_1, C_2\}) = \mathcal{S}(C_1) \times_{\mathcal{S}(C_1 \cap C_2)} \mathcal{S}(C_2)$ yields `one_partial_standard` in three lines over **every** nontrivial commutative ring $R$.
- Conversely, a division-free fiberwise pivot (rank-$\le 2$) coupling lifts every 0-cocycle $F \in Z^0(\mathcal{M}, F_R \mathcal{S})$ to $F_1 \in Z^0(\mathcal{M}^{(1)}, F_R \mathcal{S}^{(1)})$ over **every** commutative ring $R$, showing that the cohomological obstruction on any graph containing both a cycle and a degree-$\ge 3$ vertex (which yields a $K_3$ in $I(\mathcal{M})$ outside the broken cycle edge) is a permanent structural invariant of iterated Čech descent rather than a finite-depth artifact or a ring-characteristic phenomenon.
- On $\mathcal{M}_{\mathrm{paw}}$, every depth-3 context $P = \{Q_1, Q_2\} \in \mathcal{M}_{\mathrm{paw}}^{(3)}$ covers 3 of the 4 edges of the paw graph $\mathcal{M}_{\mathrm{paw}}^{(1)}$, so by pigeonhole every vertex of the 3-cycle $\{C_1, C_2, C_3\}$ carries a pure basis element in the projected 0-cocycle $F^{(0)}$, and `one_partial_standard` on $F^{(1)}$ closes compatibility along the entire cycle while flasqueness handles the pendant context $C_4 = \{3, 4\}$.

*Prior-work attribution (Nucleation NOTE-253 / NOTE-254):* David Marx's *Nucleation* ([NOTE-253](https://github.com/dmarx/nucleation/blob/063bcaa62e668b0592b2933883a16c61a8e1fc4f/record/notes.d/NOTE-253.md) and [NOTE-254](https://github.com/dmarx/nucleation/blob/36fee7ba471ed446363bda30d2d4b3fd6056a5a9/record/notes.d/NOTE-254.md#L172-L177), September 27, 2026) already notes the arbitrary-ring observation for Lemma 7.5 ([line 81](https://github.com/dmarx/nucleation/blob/063bcaa62e668b0592b2933883a16c61a8e1fc4f/record/notes.d/NOTE-253.md#L81)), gives a separate Table 5 objection to Proposition 8.2 ([lines 165–168](https://github.com/dmarx/nucleation/blob/063bcaa62e668b0592b2933883a16c61a8e1fc4f/record/notes.d/NOTE-253.md#L165-L168)), and presents a **written all-depth lifting argument** over arbitrary rings on the Abramsky–Mansfield–Barbosa (AMB) §8 example ([lines 135–150](https://github.com/dmarx/nucleation/blob/063bcaa62e668b0592b2933883a16c61a8e1fc4f/record/notes.d/NOTE-253.md#L135-L150), where four of five contexts carry genuine sections forming a clique), arguing that the distinguished section on $ABC$ escapes detection at **every depth** over $\mathbb{Z}/2\mathbb{Z}$ and $\mathbb{Z}$ (the depth-4 stopping point applies only to its explicit reported computation, not to its written argument). Cite NOTE-253 for the earlier lifting idea and all-depth objection; Oli does not claim priority for either, and leaves the earlier argument's correctness and historical priority open. Note also how the two counterexamples differ with respect to Carù's Cyclic Contextuality Property (CCP): NOTE-253 explicitly observes that its AMB example lacks CCP under the **chordless-cycle** reading, whereas Oli's diamond witness $K_4 - e$ satisfies the chordless CCP condition (`HasCCP`, witnessed by both a 3-cycle and a chordless 4-cycle) with a fixed missed section at every depth over every nontrivial commutative ring. Oli's distinct machine-checked Lean 4 contributions here are that chordless-CCP diamond refutation, the complete pure-kernel arbitrary-ring cyclic completeness proof, the exact two-way graph-site classification (`G.IsTree ∨ IsSimpleCycle G`), the $\mathcal{M}_{\mathrm{paw}}$ witness, and (in [Claim #19](../cech-cohomology-stabilization/README.md)) the sharp $|\mathcal{M}| - 1$ stabilization bound and depth-0 pure-locus characterization.

Internal statement-first and post-build checks were automated AI audits (recorded in [`formal/reviews/cech-cohomology-descent.json`](../../formal/reviews/cech-cohomology-descent.json)); external human specialist peer review and exhaustive archival priority verification remain open. Corrections, simplifications, or pointers to closely related prior work are welcome.

## Proof structure

The pure-kernel Lean 4.36.0 proof is organized into six modular files under [`formal/Publication/CechCohomologyDescent/`](../../formal/Publication/CechCohomologyDescent/):

1. **Standalone specification ([`Spec.lean`](../../formal/Publication/CechCohomologyDescent/Spec.lean)):** Defines `MeasScenario`, `EmpiricalModel` (`presheaf`, `nonempty_ctx`, `flasque`, `sheaf_global`), `IsCompatibleFamily`, `IsLC`, `IsSC`, `jointScenario`, `jointModel`, `iterJoint`, `flatten`, `FreeMod`, `resMap`, `delta0`, `delta1`, `gammaObs`, `IsCLC`, `IsCSC`, `IsCLCk`, `IsCyclicScenario`, `IsCyclicSubcover`, `HasCCP`, `IsSimpleCycle`, `graphScenario`, `diamondScenario`, `pawHypergraphScenario`, and the 5-part `CechCohomologyDescent.statement` with zero proof dependencies.
2. **Categorical core and cocycle lifting ([`Core.lean`](../../formal/Publication/CechCohomologyDescent/Core.lean)):** Proves `gammaObs_eq_zero_iff` and `not_isCLC_iff` (exactness of the snake-lemma obstruction), `compatible_lift_iter` and `compatible_descend_iter`, `one_partial_standard` (3-line arbitrary-ring functoriality replacement for `No-Z`), `project_cocycle`, `part2_cocycle_lift` (Part 2, division-free fiberwise pivot (rank-$\le 2$) lifting preserving pure basis elements), and `triangle_all_depth_survival` (all-depth persistence of any pure-basis $K_3$ in $I(\mathcal{M})$).
3. **Universal ring-independent cyclic completeness ([`CyclicCompleteness.lean`](../../formal/Publication/CechCohomologyDescent/CyclicCompleteness.lean)):** Defines `CyclicIndexing`, lifts cyclic indexings across `jointScenario`, proves `cyclic_path_standard` by induction on path length $1 \le n < m$ using `project_cocycle` and `one_partial_standard`, and proves `part1_cyclic_completeness` (Part 1).
4. **Diamond refutation and complete graph classification ([`GraphClassification.lean`](../../formal/Publication/CechCohomologyDescent/GraphClassification.lean)):** Constructs the universal equality/inequality model `graphEqIneqModel` and ring-independent 0-cocycle `graphEqIneqCocycle` on arbitrary graphs, proves `part3_diamond_refutation` (Part 3, including `HasCCP` via explicit 3-cycle and 4-cycle subcovers), proves `tree_every_section_extends` (completeness of trees at $k = 0$ by connected-subtree induction), `simpleCycle_isCyclicScenario` (completeness of simple cycles at $k = |E| - 1$), `exists_cycle_edge_and_deg3`, and `part4_graph_classification` (Part 4).
5. **Higher-dimensional sharpness witness ([`PawWitness.lean`](../../formal/Publication/CechCohomologyDescent/PawWitness.lean)):** Proves `paw_not_cyclic`, `paw_exists_SC`, `paw_depth3_covers_triangle` (abstract pigeonhole union-card-3 lemma), `paw_complete_at_3`, and `part5_paw_witness` (Part 5).
6. **Top-level assembly ([`Proof.lean`](../../formal/Publication/CechCohomologyDescent/Proof.lean)):** Combines Parts 1–5 into `CechCohomologyDescent.result : CechCohomologyDescent.statement`.

## Scope and limitations

- The theorem quantifies over **all** commutative rings `R` (with `[Nontrivial R]` wherever `basis` injectivity is needed), all finite connected measurement scenarios and empirical models matching the hypotheses of each part, all connected finite simple graphs on `Fin n` (`n ≥ 2`), and all finite outcome spaces `O`.
- The site classification (Part 4) characterizes **1-dimensional (pairwise / graph) measurement scenarios** completely. Part 5 (`M_paw`) proves that the 1-dimensional tree-or-cycle dichotomy does not apply verbatim to the intersection graph $I(\mathcal{M})$ of arbitrary higher-dimensional hypergraph covers (establishing whether two covers with *identical* intersection graphs can have opposite completeness behavior requires an explicit isomorphic-intersection-graph pair, outside Part 5); a complete classification of arbitrary higher-dimensional hypergraph covers remains an open problem.
- All models are **possibilistic empirical models** (flasque subpresheaves of the finite event sheaf satisfying global sheaf gluing, following Carù §2.1); probabilistic/signed-distribution cohomology is outside the scope of this theorem.
- `CechCohomologyDescent.result` depends strictly on `[propext, Classical.choice, Quot.sound]`, contains zero `sorry`, `admit`, `axiom`, or `native_decide`, compiles with `warningAsError = true`, and passes separate kernel replay via `leanchecker -v` on all six modules (`Spec`, `Core`, `CyclicCompleteness`, `GraphClassification`, `PawWitness`, `Proof`, all exit `0`).

## Reproduction

```bash
cd formal
lake build Publication.CechCohomologyDescent.Proof
for m in Spec Core CyclicCompleteness GraphClassification PawWitness Proof; do
  lake env leanchecker -v "Publication.CechCohomologyDescent.$m"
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

namespace CechCohomologyDescent

open scoped BigOperators

/-!
# Iterated Čech Cohomology Descent on Finite Measurement Sites

Standalone formal specification for:
1. Universal ring-independent completeness of iterated Čech cohomology on cyclic covers
   (strengthening Carù, `arXiv:1807.04203`, Theorem 7.5 from `ℤ/2ℤ` to every nontrivial
   commutative ring `R`).
2. Categorical surjectivity of 0-cocycle projection `Z⁰(M^(k+1), F_R S^(k+1)) → Z⁰(M^(k), F_R S^(k))`
   with a pure-basis-preserving lift.
3. Simultaneous refutation of Carù Proposition 8.1, Theorem 8.3 (Cyclic Contextuality Property),
   and Conjecture 9.1 on the 4-vertex, 5-edge diamond graph `K₄ - e` over every nontrivial
   commutative ring `R` and every depth `k ≥ 0`.
4. Exact two-way site classification for all connected finite simple graphs (`|V| ≥ 2`) over
   every nontrivial commutative ring `R`: iterated Čech cohomology is complete (for logical
   contextuality, equivalently for strong contextuality) iff `G` is a tree or a simple cycle.
5. Higher-dimensional sharpness witness `M_paw`: neither Vorob'ev-acyclic nor cyclic, yet
   iterated Čech cohomology is complete at `k = 3` over every nontrivial commutative ring `R`.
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

/-! ### Cyclic scenarios, CCP, graph scenarios, diamond, and `M_paw` -/

/-- A measurement scenario is *cyclic* if its intersection graph `I(M)` is a chordless cycle
of length `m ≥ 3` (Carù Definition 6.1). -/
def IsCyclicScenario (sc : MeasScenario) : Prop :=
  ∃ (m : ℕ) (_ : 3 ≤ m) (e : Fin m ≃ Ctx sc),
    ∀ i j : Fin m, i ≠ j →
      (((e i).1 ∩ (e j).1).Nonempty ↔
        (j.1 = (i.1 + 1) % m ∨ i.1 = (j.1 + 1) % m))

/-- A subcover `D ⊆ sc.M` whose intersection graph is a chordless cycle of length `m ≥ 3`. -/
def IsCyclicSubcover (sc : MeasScenario) (D : Finset (Finset sc.X)) : Prop :=
  D ⊆ sc.M ∧
  ∃ (m : ℕ) (_ : 3 ≤ m) (e : Fin m ≃ {C : Finset sc.X // C ∈ D}),
    ∀ i j : Fin m, i ≠ j →
      (((e i).1 ∩ (e j).1).Nonempty ↔
        (j.1 = (i.1 + 1) % m ∨ i.1 = (j.1 + 1) % m))

/-- Logical contextuality of `em` restricted to a subcover `D ⊆ sc.M` at `(C₀, s₀)`. -/
def IsLCOnSubcover (sc : MeasScenario) (em : EmpiricalModel sc)
    (D : Finset (Finset sc.X)) (C₀ : {C : Finset sc.X // C ∈ D}) (s₀ : Section sc C₀.1) : Prop :=
  ¬ ∃ f : (C : {C : Finset sc.X // C ∈ D}) → Section sc C.1,
      (∀ C, f C ∈ em.S C.1) ∧
      (∀ C C',
        restrictSec Finset.inter_subset_left (f C) =
        restrictSec Finset.inter_subset_right (f C')) ∧
      f C₀ = s₀

/-- Cyclic Contextuality Property (`CCP`, Carù Definition 8.1): every logically contextual
section is already logically contextual on some cyclic subcover containing its context. -/
def HasCCP (sc : MeasScenario) (em : EmpiricalModel sc) : Prop :=
  ∀ (C₀ : Ctx sc) (s₀ : Section sc C₀.1), s₀ ∈ em.S C₀.1 →
    IsLC sc em C₀ s₀ →
    ∃ (D : Finset (Finset sc.X)) (hC₀ : C₀.1 ∈ D),
      IsCyclicSubcover sc D ∧ IsLCOnSubcover sc em D ⟨C₀.1, hC₀⟩ s₀

/-- A finite simple graph `G` on `Fin n` is a *simple cycle* iff it is connected and 2-regular. -/
def IsSimpleCycle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ ∀ v : Fin n, (G.neighborFinset v).card = 2

/-- The 1-dimensional (pairwise) measurement scenario associated to a connected finite simple
graph `G` on `n ≥ 2` vertices with finite outcome spaces `O`. -/
def graphScenario {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ n)
    (O : Fin n → Type) [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)] : MeasScenario where
  X := Fin n
  M := Finset.univ.filter (fun e : Finset (Fin n) => ∃ u v : Fin n, G.Adj u v ∧ e = {u, v})
  O := O
  nonempty_cover := by
    obtain ⟨p⟩ := hconn ⟨0, by omega⟩ ⟨1, by omega⟩
    match p with
    | .cons hadj _ =>
      exact ⟨{⟨0, by omega⟩, _},
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, by omega⟩, _, hadj, rfl⟩⟩
  nonempty_ctx := by
    intro e he
    obtain ⟨u, v, _, rfl⟩ := (Finset.mem_filter.mp he).2
    exact ⟨u, Finset.mem_insert_self u {v}⟩
  antichain := by
    intro e he e' he' hsub
    obtain ⟨u₁, v₁, h₁, rfl⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨u₂, v₂, h₂, rfl⟩ := (Finset.mem_filter.mp he').2
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_pair h₁.ne, Finset.card_pair h₂.ne]
  covers := by
    intro u
    have hex : ∃ v : Fin n, u ≠ v := by
      by_cases h0 : u = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by subst h0; intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    obtain ⟨v, huv⟩ := hex
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact False.elim (huv rfl)
    | @cons _ w _ hadj _ =>
      exact ⟨{u, w}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, w, hadj, rfl⟩,
        Finset.mem_insert_self u {w}⟩
  connected := by
    intro e₁ he₁ e₂ he₂
    obtain ⟨u₁, v₁, h₁, rfl⟩ := (Finset.mem_filter.mp he₁).2
    obtain ⟨u₂, v₂, h₂, rfl⟩ := (Finset.mem_filter.mp he₂).2
    obtain ⟨p⟩ := hconn u₁ u₂
    suffices ∀ {a b : Fin n} (q : G.Walk a b) (E : Finset (Fin n)),
        E ∈ Finset.univ.filter (fun e : Finset (Fin n) => ∃ u v : Fin n, G.Adj u v ∧ e = {u, v}) →
        a ∈ E →
        ∃ E', E' ∈ Finset.univ.filter (fun e : Finset (Fin n) => ∃ u v : Fin n, G.Adj u v ∧ e = {u, v}) ∧
          b ∈ E' ∧
          Relation.ReflTransGen
            (fun A B =>
              A ∈ Finset.univ.filter (fun e : Finset (Fin n) => ∃ u v : Fin n, G.Adj u v ∧ e = {u, v}) ∧
              B ∈ Finset.univ.filter (fun e : Finset (Fin n) => ∃ u v : Fin n, G.Adj u v ∧ e = {u, v}) ∧
              (A ∩ B).Nonempty)
            E E' by
      obtain ⟨E', hE'M, hu₂E', hwalk⟩ := this p {u₁, v₁} he₁ (Finset.mem_insert_self u₁ {v₁})
      exact hwalk.tail ⟨hE'M, he₂, ⟨u₂, Finset.mem_inter.mpr ⟨hu₂E', Finset.mem_insert_self u₂ {v₂}⟩⟩⟩
    intro a b q
    induction q with
    | nil =>
      intro E hEM haE
      exact ⟨E, hEM, haE, .refl⟩
    | @cons x y z hxy q' ih =>
      intro E hEM hxE
      have hxyM : ({x, y} : Finset (Fin n)) ∈
          Finset.univ.filter (fun e : Finset (Fin n) => ∃ u v : Fin n, G.Adj u v ∧ e = {u, v}) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, y, hxy, rfl⟩
      have hstep : Relation.ReflTransGen
          (fun A B =>
            A ∈ Finset.univ.filter (fun e : Finset (Fin n) => ∃ u v : Fin n, G.Adj u v ∧ e = {u, v}) ∧
            B ∈ Finset.univ.filter (fun e : Finset (Fin n) => ∃ u v : Fin n, G.Adj u v ∧ e = {u, v}) ∧
            (A ∩ B).Nonempty)
          E {x, y} :=
        Relation.ReflTransGen.single ⟨hEM, hxyM, ⟨x, Finset.mem_inter.mpr ⟨hxE, Finset.mem_insert_self x {y}⟩⟩⟩
      obtain ⟨E', hE'M, hzE', hrest⟩ := ih {x, y} hxyM (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      exact ⟨E', hE'M, hzE', hstep.trans hrest⟩

/-- The 4-vertex, 5-edge diamond graph `K₄ - e` (missing edge `{2, 3}`). -/
def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, fun h' => h (by tauto)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance : DecidableRel diamondGraph.Adj := by
  intro u v; dsimp [diamondGraph]; infer_instance

lemma diamondGraph_connected : diamondGraph.Connected := by
  refine ⟨fun u v => ?_⟩
  by_cases huv : u = v
  · subst huv; exact ⟨.nil⟩
  · by_cases hadj : diamondGraph.Adj u v
    · exact ⟨SimpleGraph.Walk.cons hadj .nil⟩
    · have h0u : diamondGraph.Adj u 0 := by
        refine ⟨?_, ?_⟩
        · intro h; subst h; exact hadj ⟨huv, by intro hc; rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)⟩
        · intro hc; rcases hc with ⟨_, h1⟩ | ⟨_, h1⟩ <;> exact absurd h1 (by decide)
      have h0v : diamondGraph.Adj 0 v := by
        refine ⟨?_, ?_⟩
        · intro h; subst h; exact hadj ⟨huv, by intro hc; rcases hc with ⟨_, h1⟩ | ⟨_, h1⟩ <;> exact absurd h1 (by decide)⟩
        · intro hc; rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
      exact ⟨SimpleGraph.Walk.cons h0u (SimpleGraph.Walk.cons h0v .nil)⟩

/-- The 4-vertex, 5-edge diamond measurement scenario with 3 outcomes per measurement. -/
def diamondScenario : MeasScenario :=
  graphScenario diamondGraph diamondGraph_connected (by decide) (fun _ => Fin 3)

/-- The 4-context paw-intersection hypergraph `M_paw = {{0,1,3}, {1,2}, {2,0}, {3,4}}` on `Fin 5`. -/
def pawHypergraphScenario
    (O : Fin 5 → Type) [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)] : MeasScenario where
  X := Fin 5
  M := {{0, 1, 3}, {1, 2}, {2, 0}, {3, 4}}
  O := O
  nonempty_cover := ⟨{0, 1, 3}, by decide⟩
  nonempty_ctx := by
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl <;> decide
  antichain := by
    intro C hC C' hC' hsub
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hC'
    rcases hC with rfl | rfl | rfl | rfl <;>
    rcases hC' with rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd hsub (by decide)
  covers := by
    intro x
    fin_cases x
    · exact ⟨{0, 1, 3}, by decide, by decide⟩
    · exact ⟨{0, 1, 3}, by decide, by decide⟩
    · exact ⟨{1, 2}, by decide, by decide⟩
    · exact ⟨{0, 1, 3}, by decide, by decide⟩
    · exact ⟨{3, 4}, by decide, by decide⟩
  connected := by
    intro C hC C' hC'
    let rel : Finset (Fin 5) → Finset (Fin 5) → Prop :=
      fun A B =>
        A ∈ ({({0, 1, 3} : Finset (Fin 5)), {1, 2}, {2, 0}, {3, 4}} : Finset (Finset (Fin 5))) ∧
        B ∈ ({({0, 1, 3} : Finset (Fin 5)), {1, 2}, {2, 0}, {3, 4}} : Finset (Finset (Fin 5))) ∧
        (A ∩ B).Nonempty
    have hto0 : ∀ A ∈ ({({0, 1, 3} : Finset (Fin 5)), {1, 2}, {2, 0}, {3, 4}} : Finset (Finset (Fin 5))),
        Relation.ReflTransGen rel A {0, 1, 3} := by
      intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl
      · exact .refl
      · exact .single ⟨by decide, by decide, ⟨1, by decide⟩⟩
      · exact .single ⟨by decide, by decide, ⟨0, by decide⟩⟩
      · exact .single ⟨by decide, by decide, ⟨3, by decide⟩⟩
    have hfrom0 : ∀ B ∈ ({({0, 1, 3} : Finset (Fin 5)), {1, 2}, {2, 0}, {3, 4}} : Finset (Finset (Fin 5))),
        Relation.ReflTransGen rel {0, 1, 3} B := by
      intro B hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl
      · exact .refl
      · exact .single ⟨by decide, by decide, ⟨1, by decide⟩⟩
      · exact .single ⟨by decide, by decide, ⟨0, by decide⟩⟩
      · exact .single ⟨by decide, by decide, ⟨3, by decide⟩⟩
    exact (hto0 C hC).trans (hfrom0 C' hC')

/-- Main 5-part statement of `CechCohomologyDescent`:
1. Universal ring-independent completeness on all cyclic covers (generalizing Carù Theorem 7.5).
2. Categorical 0-cocycle lifting across joint models preserving pure basis elements.
3. Simultaneous refutation of Carù Proposition 8.1, Theorem 8.3 (CCP), and Conjecture 9.1 on
   the 4-vertex, 5-edge diamond graph `K₄ - e`.
4. Complete two-way site classification for all connected finite simple graphs (`|V| ≥ 2`) over
   every nontrivial commutative ring `R`: completeness holds iff `G` is a tree or a simple cycle.
5. Higher-dimensional sharpness witness `M_paw`: neither acyclic nor cyclic, yet complete at `k = 3`. -/
def statement : Prop :=
  -- Part 1: Universal ring-independent cyclic completeness.
  (∀ (R : Type) [CommRing R] [Nontrivial R]
     (sc : MeasScenario) (em : EmpiricalModel sc),
     IsCyclicScenario sc →
     (∀ (C₀ : Ctx sc) (s₀ : Section sc C₀.1), s₀ ∈ em.S C₀.1 →
       (IsLC sc em C₀ s₀ ↔ IsCLCk R (sc.M.card - 1) sc em C₀ s₀)) ∧
     (IsSC sc em ↔
      IsCSC R (iterJoint (sc.M.card - 1) ⟨sc, em⟩).1
              (iterJoint (sc.M.card - 1) ⟨sc, em⟩).2)) ∧
  -- Part 2: Categorical 0-cocycle lifting preserving pure basis elements.
  (∀ (R : Type) [CommRing R]
     (sc : MeasScenario) (em : EmpiricalModel sc)
     (F : CechC0 R sc em),
     F ∈ LinearMap.ker (delta0 R sc em) →
     ∃ (F₁ : CechC0 R (jointScenario sc) (jointModel sc em)),
       F₁ ∈ LinearMap.ker (delta0 R (jointScenario sc) (jointModel sc em)) ∧
       (∀ (P : Ctx (jointScenario sc)) (C : Ctx sc) (hC : C ∈ P.1),
         resMap R (jointScenario sc) (jointModel sc em)
           (Finset.singleton_subset_iff.mpr hC) (F₁ P) =
         singletonEquivFreeMod R sc em C (F C)) ∧
       (∀ (P : Ctx (jointScenario sc))
          (s : Section (jointScenario sc) P.1) (hs : s ∈ (jointModel sc em).S P.1),
         (∀ (C : {C : Ctx sc // C ∈ P.1}),
           F C.1 = basis R ⟨s C, ((mem_jointModel_S sc em P.1 s).mp hs).1 C⟩) →
         F₁ P = basis R ⟨s, hs⟩)) ∧
  -- Part 3: Simultaneous refutation of Carù Prop. 8.1, Thm. 8.3 (CCP), and Conj. 9.1 on K₄ - e.
  (∃ (em : EmpiricalModel diamondScenario),
     IsSC diamondScenario em ∧
     HasCCP diamondScenario em ∧
     ∃ (C₀ : Ctx diamondScenario) (s₀ : Section diamondScenario C₀.1),
       s₀ ∈ em.S C₀.1 ∧
       IsLC diamondScenario em C₀ s₀ ∧
       ∀ (R : Type) [CommRing R] [Nontrivial R] (k : ℕ),
         ¬ IsCSC R (iterJoint k ⟨diamondScenario, em⟩).1
                   (iterJoint k ⟨diamondScenario, em⟩).2 ∧
         ¬ IsCLCk R k diamondScenario em C₀ s₀) ∧
  -- Part 4: Complete two-way site classification for all connected finite simple graphs.
  (∀ (R : Type) [CommRing R] [Nontrivial R]
     (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
     (hconn : G.Connected),
     ((∀ (O : Fin n → Type) [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)]
         (em : EmpiricalModel (graphScenario G hconn hn O)),
         ∃ k : ℕ, ∀ (C₀ : Ctx (graphScenario G hconn hn O))
                    (s₀ : Section (graphScenario G hconn hn O) C₀.1),
           s₀ ∈ em.S C₀.1 →
           (IsLC (graphScenario G hconn hn O) em C₀ s₀ ↔
            IsCLCk R k (graphScenario G hconn hn O) em C₀ s₀)) ↔
      (G.IsTree ∨ IsSimpleCycle G)) ∧
     ((∀ (O : Fin n → Type) [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)]
         (em : EmpiricalModel (graphScenario G hconn hn O)),
         ∃ k : ℕ,
           IsSC (graphScenario G hconn hn O) em ↔
           IsCSC R (iterJoint k ⟨graphScenario G hconn hn O, em⟩).1
                   (iterJoint k ⟨graphScenario G hconn hn O, em⟩).2) ↔
      (G.IsTree ∨ IsSimpleCycle G))) ∧
  -- Part 5: Higher-dimensional sharpness witness M_paw (neither acyclic nor cyclic, complete at k = 3).
  (¬ IsCyclicScenario (pawHypergraphScenario (fun _ => Fin 3)) ∧
   (∃ em : EmpiricalModel (pawHypergraphScenario (fun _ => Fin 3)),
     IsSC (pawHypergraphScenario (fun _ => Fin 3)) em) ∧
   ∀ (R : Type) [CommRing R] [Nontrivial R]
     (O : Fin 5 → Type) [∀ x, Fintype (O x)] [∀ x, DecidableEq (O x)]
     (em : EmpiricalModel (pawHypergraphScenario O)),
     (∀ (C₀ : Ctx (pawHypergraphScenario O))
        (s₀ : Section (pawHypergraphScenario O) C₀.1),
       s₀ ∈ em.S C₀.1 →
       (IsLC (pawHypergraphScenario O) em C₀ s₀ ↔
        IsCLCk R 3 (pawHypergraphScenario O) em C₀ s₀)) ∧
     (IsSC (pawHypergraphScenario O) em ↔
      IsCSC R (iterJoint 3 ⟨pawHypergraphScenario O, em⟩).1
              (iterJoint 3 ⟨pawHypergraphScenario O, em⟩).2))

end CechCohomologyDescent
```

[Automated scope and significance audit](../../formal/reviews/cech-cohomology-descent.json)

<!-- END LEAN CLAIM -->
