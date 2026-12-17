# Uniform Exponential Nonvanishing and Inhomogeneous Alon–Jaeger–Tarsi Bounds for All Primes $p \ge 5$ ($0 \le n \le 7 \cdot 2^{p-4} - 2$)

**Standalone Research Manuscript · 16 December 2026**
*Oli Research (with pure-kernel Lean 4.36.0 verification)*

---

## Abstract

Let $p \ge 5$ be a prime and let $M \in \mathrm{GL}_n(\mathbb{F}_p)$ be any invertible $n \times n$ matrix over $\mathbb{F}_p$. The Alon–Jaeger–Tarsi (AJT) conjecture predicts the existence of a vector $x \in \mathbb{F}_p^n$ such that both $x$ and $Mx$ are nowhere zero. Prior uniform prime-field bounds established ordinary homogeneous AJT for $n < 2^{p-2}$ (Yu, 1999) and closed the permanent-rank equality boundary to $n \le 2^{p-2}$ uniformly (and $n \le 10$ at $p = 5$; Zeng–Liu–Ratnavelu, 2026, using Kisley–Shader's 2025 permanent-rank rigidity theorem).

We prove that for **every prime $p \ge 5$**, **every dimension $0 \le n \le 7 \cdot 2^{p-4} - 2$**, and **every $M \in \mathrm{GL}_n(\mathbb{F}_p)$**, the truncated degree-$2n$ polynomial product satisfies
$$\left(\prod_{i=1}^n X_i\right)\left(\prod_{r=1}^n (MX)_r\right) \not\equiv 0 \pmod{X_1^p, \dots, X_n^p}.$$
As immediate algebraic consequences, both the stronger **modular group-ring two-basis product**
$$\prod_{i=1}^n (1 - g^{e_i}) \prod_{r=1}^n (1 - g^{M_r}) \ne 0 \quad \text{in } \mathbb{F}_p[\mathbb{F}_p^n]$$
and the **inhomogeneous Alon–Jaeger–Tarsi property** (for every pair of forbidden vectors $c, d \in \mathbb{F}_p^n$, there exists $x \in \mathbb{F}_p^n$ with $x_i \ne c_i$ and $(Mx)_i \ne d_i$ for all $i$) hold unconditionally for all $0 \le n \le 7 \cdot 2^{p-4} - 2$. This improves the uniform exponential constant by **75% over $2^{p-2}$ across every prime $p \ge 5$** and establishes $n \le 12$ at $p = 5$, $n \le 54$ at $p = 7$, $n \le 894$ at $p = 11$, and $n \le 7 \cdot 2^{75} - 2$ at $p = 79$ purely algebraically without computer search.

The proof introduces two self-contained algebraic mechanisms for squarefree-differential polynomials ($D_r^2 Q = 0$ for an invertible basis of directional derivatives $D_r$):
1. **General Equality Rigidity:** Differentiating once in a maximum-support monomial set $S$ ($|S| = s$) lowers both the minimum and maximum exponent caps by $1$ and forces $d - s \le s$; equality $d = 2s$ forces $\partial_S Q = c \prod_{i \in S} X_i$ (all exponents $\le 1$), excluding equality at *every* reduction step ($d \ge 2(d - s) + 1$) and yielding a self-contained proof of Kisley–Shader Theorem 4.8 in characteristic $\ne 2$.
2. **Capped Degree-5 Exclusion ($g_3 \ge 6$):** Every nonzero homogeneous degree-5 squarefree-differential polynomial over $\mathbb{F}_p$ ($p \ge 5$) cannot have all surviving monomials capped at maximum exponent equal to $3$.

The main theorem (`twoBasisProd M ≠ 0 ∧ SatisfiesInhomAJT M` for all primes $p \ge 5$, $n + 2 \le 7 \cdot 2^{p-4}$, and $M \in \mathrm{GL}_n(\mathbb{F}_p)$) is **mechanically verified end-to-end in pure-kernel Lean 4.36.0** under `formal/Publication/AlonJaegerTarsiUniform/` with `warningAsError = true`, zero `sorry`/`admit`/`native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, and isolated `leanchecker` replay. The general Alon–Jaeger–Tarsi conjecture for arbitrary $n$ at open primes ($5 \le p \le 61$ and $p = 79$) remains open; the first open dimension for leading-degree nonvanishing at $p = 5$ is $n = 13$.

---

## 1. Worked Example and Boundary Check

Fix $p = 5$ ($7 \cdot 2^{5-4} - 2 = 12$) and take the $12 \times 12$ block-diagonal matrix $M \in \mathrm{GL}_{12}(\mathbb{F}_5)$ formed from six $2 \times 2$ Hadamard blocks $\bigl(\begin{smallmatrix} 1 & 1 \\ 1 & -1 \end{smallmatrix}\bigr)$. Its row product is
$$Q(X) = \prod_{i=1}^6 (X_{2i-1} + X_{2i})(X_{2i-1} - X_{2i}) = \prod_{i=1}^6 (X_{2i-1}^2 - X_{2i}^2).$$
Expanding gives the surviving monomial $X_1^2 X_3^2 X_5^2 X_7^2 X_9^2 X_{11}^2$ with coefficient $1$. Multiplying by $\prod_{i=1}^{12} X_i$ produces exponent vector $(3,1,3,1,3,1,3,1,3,1,3,1)$ — every exponent is strictly below $5$, so $(\prod X_i)(\prod (MX)_i) \not\equiv 0 \pmod{X_i^5}$. By Combinatorial Nullstellensatz reduction ($X_i^5 = X_i$), for *any* forbidden vectors $c, d \in \mathbb{F}_5^{12}$ the polynomial $\prod_i (X_i - c_i)\prod_i ((MX)_i - d_i)$ retains that nonzero top monomial and therefore cannot vanish on all of $\mathbb{F}_5^{12}$, giving a point $x$ avoiding both $c$ and $d$.

The hypothesis $p \ge 5$ is essential: at $p = 3$, the single $2 \times 2$ Hadamard block $M = \bigl(\begin{smallmatrix} 1 & 1 \\ 1 & -1 \end{smallmatrix}\bigr) \in \mathrm{GL}_2(\mathbb{F}_3)$ has determinant $-2 \equiv 1 \pmod 3$, yet for every $x \in \{1, 2\}^2$ either $x_1 = x_2$ (so $(Mx)_2 = 0$) or $x_1 = -x_2$ (so $(Mx)_1 = 0$), and $X_1 X_2 (X_1^2 - X_2^2) = X_1^3 X_2 - X_1 X_2^3 \equiv 0 \pmod{X_1^3, X_2^3}$. Similarly, dropping invertibility (`IsUnit M.det`) fails immediately for $M = 0$ at $c = d = 0$.

The theorem proved here shows that **no invertible matrix $M \in \mathrm{GL}_{12}(\mathbb{F}_5)$** (and no $M \in \mathrm{GL}_n(\mathbb{F}_p)$ with $p \ge 5$ and $n \le 7 \cdot 2^{p-4} - 2$) can cancel every term with all exponents $\le p - 2$: if every surviving monomial of $Q = \operatorname{trunc}_p(\prod (MX)_r)$ had some exponent equal to $p - 1$, iterating support reduction $p - 4$ times would drop the common lower and upper exponent cap from $p - 1$ down to $3$ with strict inequality $d_a \ge 2 d_{a-1} + 1$ at each step, forcing $n \ge 7 \cdot 2^{p-4} - 1$ once capped degree $5$ is ruled out.

---

## 2. Literature Audit and Quantitative Comparison

The Alon–Jaeger–Tarsi conjecture (Jaeger 1981; Alon–Tarsi 1989) asserts that for every finite field $\mathbb{F}_q$ with $q \ge 4$ and every $M \in \mathrm{GL}_n(\mathbb{F}_q)$, there exists $x \in (\mathbb{F}_q^\times)^n$ with $Mx \in (\mathbb{F}_q^\times)^n$.

| Milestone | Scope | Method | Uniform bound for primes $p \ge 5$ | $p = 5$ | $p = 7$ | $p = 11$ | $p = 79$ |
|---|---|---|---:|---:|---:|---:|---:|
| Alon & Tarsi (1989) | Non-prime $q = p^r$ ($r \ge 2$) | Polynomial method | — | — | — | — | — |
| Nagy & Pach (2023) | Prime $p \ge 67$, $p \ne 79$ | Group-ring $S_1$-sets | All $n$ for $p \ge 67, p \ne 79$ | — | — | — | Open |
| Yang Yu (JCTA 1999) | Ordinary homogeneous AJT | Permanent rank $\operatorname{prank}(M) \ge n/2$ | $n < 2^{p-2} = 4 \cdot 2^{p-4}$ | 7 | 31 | 511 | $4 \cdot 2^{75} - 1$ |
| Kisley & Shader (*COT* 2025, Thm. 4.8) | Matrix classification ($\operatorname{char} \ne 2$) | $\operatorname{prank}(A) = \frac{1}{2}\operatorname{rank}(A) \Rightarrow$ Hadamard $2 \times 2$ blocks | — | — | — | — | — |
| Zeng–Liu–Ratnavelu (Aug 2026) & concurrent $\mathbb{F}_5$ preprints | Ordinary homogeneous AJT | Boundary closure via Kisley–Shader + small-dim $\mathbb{F}_5$ analysis | $n \le 2^{p-2}$ *(uniform)* | 8 *(10 special)* | 32 | 512 | $4 \cdot 2^{75}$ |
| **This work (Dec 2026, Lean 4.36.0)** | **Leading nonvanishing, group-ring, inhom. AJT** | **General equality rigidity + capped degree-5 exclusion ($g_3 \ge 6$)** | **$n \le 7 \cdot 2^{p-4} - 2$** | **12** | **54** | **894** | **$7 \cdot 2^{75} - 2$** |

**Distinction from prior work:**
1. **Stronger conclusion:** Every bound above establishes the strictly stronger modular group-ring identity `twoBasisProd M ≠ 0` in $\mathbb{F}_p[\mathbb{F}_p^n]$ and inhomogeneous AJT (`SatisfiesInhomAJT M`) for all forbidden pairs $(c, d)$, whereas permanent-rank boundary proofs using explicit Hadamard-block witness construction only establish homogeneous AJT.
2. **Purely algebraic & uniform:** Even at $p = 5$, dimensions $n = 8, 9, 10, 11, 12$ follow uniformly from the same proof with zero case enumeration or computer search.
3. **Self-contained rigidity:** General equality rigidity operates on *arbitrary* squarefree-differential polynomials $Q$, not just full linear-form products $P_M$, so equality is excluded at every depth of the recursion rather than only at the top level.

---

## 3. Algebraic Framework and Support Reduction

Fix a prime $p \ge 5$ and work in the truncated polynomial ring
$$R_m = \mathbb{F}_p[X_1, \dots, X_m] / (X_1^p, \dots, X_m^p),$$
identified canonically with polynomials whose individual exponents are all $< p$ via the truncation map $\operatorname{trunc}_p$. Partial derivatives $\partial_i$ and invertible linear substitutions $\operatorname{linSubst}_M$ descend cleanly to $R_m$ because $(\sum_j M_{ij} X_j)^p = \sum_j M_{ij}^p X_j^p \equiv 0$.

For $M \in \mathrm{GL}_m(\mathbb{F}_p)$ and $B = M^{-1}$, define the dual directional derivatives
$$D_r = \sum_{i=1}^m B_{ir} \partial_i \qquad (r = 1, \dots, m).$$
A polynomial $Q \in R_m$ is *squarefree in the $Y = MX$ coordinates* if and only if $D_r^2 Q = 0$ for all $r$ (since $j(j-1) \in \mathbb{F}_p^\times$ for $2 \le j < p$). For $Q = \operatorname{trunc}_p(\prod_{r=1}^m (MX)_r)$:
- $Q$ is nonzero, homogeneous of degree $m$, and satisfies $D_r^2 Q = 0$ for all $r$.
- Every surviving monomial $\alpha \in \operatorname{supp}(Q)$ automatically satisfies $\alpha_i \le p - 1$ for all $i$.
- If $\operatorname{trunc}_p((\prod_{i=1}^m X_i) Q) = 0$, then every $\alpha \in \operatorname{supp}(Q)$ must satisfy $\max_i \alpha_i = p - 1$.

**Support Reduction Lemma.** Let $Q \in R_m$ be nonzero, homogeneous of degree $d$, and annihilated by $D_r^2$ for an invertible basis $B$. Let $S \subseteq \{1, \dots, m\}$ be a monomial support of maximum cardinality $s = |S|$ among $\operatorname{supp}(Q)$, and let $U = (\prod_{i \in S} \partial_i) Q$. Then:
1. $U$ is nonzero, homogeneous of degree $d - s$, and depends only on the variables $\{X_i : i \in S\}$.
2. Every surviving monomial $\gamma \in \operatorname{supp}(U)$ arises as $\gamma = \alpha|_S - \mathbf{1}_S$ for some $\alpha \in \operatorname{supp}(Q)$ with $\operatorname{supp}(\alpha) = S$. Hence if every $\alpha \in \operatorname{supp}(Q)$ satisfies $\max_i \alpha_i = a$ ($a \ge 4$), then every $\gamma \in \operatorname{supp}(U)$ satisfies $\max_{i \in S} \gamma_i = a - 1$.
3. The restricted columns $\{B_{S, r}\}$ span $\mathbb{F}_p^S$, so picking $s$ independent columns yields an invertible $s \times s$ basis $B'$ with $(D'_j)^2 U = 0$. Since $U$ is squarefree in the $s$ variables $Y' = (B')^{-1} X_S$, we have $d - s \le s$.

---

## 4. General Equality Rigidity ($d \ge 2(d - s) + 1$ at Every Step)

**Theorem 1 (General Equality Rigidity).** *Let $p \ge 5$ be prime, $Q \in R_m$ nonzero, homogeneous of degree $d = 2s$, annihilated by $D_r^2$ for an invertible $B$, with maximum monomial support size $s$. Then for every support $S$ of size $s$ with $U = (\prod_{i \in S} \partial_i) Q \ne 0$, we have*
$$U = c \prod_{i \in S} X_i \qquad (c \in \mathbb{F}_p^\times).$$
*In particular, if every monomial of $U$ has some exponent $\ge 2$, equality $d = 2s$ is impossible, so $d \ge 2(d - s) + 1$.*

**Proof sketch (fully formalized in [`GeneralRigidity.lean`](../../formal/Publication/AlonJaegerTarsiUniform/GeneralRigidity.lean)):**
1. Since $U$ is homogeneous of degree $s$ and squarefree in $s$ independent linear forms $Y' = M' X_S$ ($M' = W^{-1}$), $U = c \operatorname{trunc}_p(\prod_{a=1}^s (M' X_S)_a)$. For any direction $v \in \mathbb{F}_p^S$ with $D_v^2 U = 0$, evaluating the coefficient of $\mathbf{1} - e_a - e_b$ ($a \ne b$) in $Y'$-coordinates yields $2 (M' v)_a (M' v)_b = 0$, so every projected column $B_{S, r}$ is either zero or lies on one of the $s$ dual lines spanned by the columns of $W$.
2. Fix $i_0 \in S$, set $A = S \setminus \{i_0\}$ ($|A| = s - 1$), and consider $V = (\prod_{i \in A} \partial_i) Q$ (degree $s + 1$). By maximality of $s$, $\partial_{j_1} \partial_{j_2} V = 0$ for all distinct $j_1, j_2 \notin A$. There must be a second active variable $j_0 \notin S$ with $\partial_{j_0} V \ne 0$ (otherwise $V$ depends only on $S$, impossible since degree $s + 1 > s$).
3. Project the $s$ active lines of $B_{S, \cdot}$ onto $A$.
   - *Case 1 (all $s$ projections are pairwise nonproportional):* Each active column on $A \cup \{j_0\}$ projects to the same $s$ lines on $A$, so the $s + 1$ rows $B_A, B_{i_0}, B_{j_0}$ all lie in an $s$-dimensional space of tag functions indexed by those $s$ classes — contradicting invertibility of $B$.
   - *Case 2 (two lines project to the same line on $A$):* Change coordinates on $A$ so the $s - 1$ distinct projected lines become standard basis vectors $e_1, \dots, e_{s-1}$, with line $l_0$ split into two distinct slopes $a_j \ne b_j$ for each split active variable $j \notin A$. Evaluating the $1_A$-coefficient of $D_r^2 V = 0$ on normalized columns $r$ over $l_0$ expresses each split variable's contribution as
     $$\lambda_j \big(4 a_j b_j c_j - (a_j + b_j) c_j^2\big) = -\lambda_j (a_j - b_j)^2 c_j + \lambda_j (a_j + b_j) a_j b_j,$$
     using $c_j^2 = (a_j + b_j) c_j - a_j b_j$. Thus the nontrivial combination $\sum_{j \in \mathrm{Split}} (-\lambda_j (a_j - b_j)^2) B_j$ lies in the span of the $s - 1$ rows $B_A$, contradicting invertibility of $B$.
4. Consequently every $i_0 \in S$ admits a *vertical* column of $B$ supported purely at $i_0$ on $S$. Thus every column of $M'$ has at most one nonzero entry, making $M'$ a monomial matrix and $U = c' \prod_{i \in S} X_i$. $\square$

---

## 5. Capped Degree-5 Exclusion ($g_3 \ge 6$) and the $7 \cdot 2^{p-4} - 2$ Theorem

**Theorem 2 (Capped Degree-5 Exclusion).** *Let $p \ge 5$ be prime, $B \in \mathrm{GL}_m(\mathbb{F}_p)$, and $Q \in R_m$ homogeneous of degree $5$ with $D_r^2 Q = 0$ for all $r$. If every surviving monomial $\alpha \in \operatorname{supp}(Q)$ satisfies $\max_i \alpha_i = 3$, then $Q = 0$.*

**Proof (fully formalized in [`Proof.lean`](../../formal/Publication/AlonJaegerTarsiUniform/Proof.lean)):**
Define the totally symmetric 5-tensor $T_{abcde} = (\partial_a \partial_b \partial_c \partial_d \partial_e Q)(0)$. Since every monomial of $Q$ has degree $5$ and max exponent exactly $3$, only $(3, 2)$ and $(3, 1, 1)$ terms exist: $T_{iiiii} = 0$, $T_{iiiij} = 0$, and $T_{abcde} = 0$ unless some index repeats exactly $3$ times. Set $b_{ij} = T_{iiijj} = 12 Q_{3e_i + 2e_j}$ ($i \ne j$), $A_{ijk} = T_{iiijk} = 6 Q_{3e_i + e_j + e_k}$ (distinct $i, j, k$), $u_i = B_{i, \cdot}$, and $L_i = u_i^{\circ 2}$ (entrywise square). Differentiating $D_r^2 Q = 0$ at $(i, j, k)$, $(i, i, j)$, and $(i, i, i)$ yields:
$$A_{ijk} L_i + A_{jik} L_j + A_{kij} L_k = 0 \qquad (i, j, k \text{ distinct}), \tag{1}$$
$$b_{ji} L_j + 2 u_i \left(b_{ij} u_j + \sum_{k \ne i, j} A_{ijk} u_k\right) = 0 \qquad (i \ne j), \tag{2}$$
$$\sum_{j \ne i} u_j \left(\sum_{k \ne i} T_{iiijk} u_k\right) = 0. \tag{3}$$

**Step 1 (No $b_{ji} \ne 0$ between independent squares).** Suppose $L_i, L_j$ are linearly independent and $b_{ji} \ne 0$.
- By (2), $\operatorname{supp}(u_j) \subseteq \operatorname{supp}(u_i)$, and every $h$ with $L_h \in \operatorname{span}(L_i, L_j)$ vanishes off $\operatorname{supp}(u_i)$.
- Substituting $L_j = -\frac{2}{b_{ji}} u_i (b_{ij} u_j + \sum_{h \ne i, j} A_{ijh} u_h)$ into (2) for any third class $L_k = \alpha L_i + \beta L_j$ ($\alpha, \beta \ne 0$) produces a $u_i$-term $b_{ki} \alpha u_i$ with no cancelling $u_i$-term because $T_{iiiik} = 0$, forcing $b_{ki} = 0$ and $A_{ijk} = A_{ikj} = 0$. Together with (1) on $\operatorname{class}(j)$, this gives $A_{ijk} = 0$ for all $k \notin \operatorname{class}(i)$.
- If $b_{ij} \ne 0$ as well, applying the same elimination to $(j, k)$ for $k \in \operatorname{class}(i) \setminus \{i\}$ forces $b_{kj} = b_{jk} = 0$, then $A_{kji} = 0$, then $A_{ijk} = 0$ for all $k \ne i, j$, reducing (2) to $b_{ji} u_j + 2 b_{ij} u_i = 0$ everywhere — contradiction.
- Hence $b_{ij} = 0$. Let $I = \{l \in \operatorname{class}(i) : b_{jl} \ne 0\}$. For every $l \in I$, (2) expresses $\lambda u_l \in \operatorname{span}\{u_k : k \in I\}$ where $\lambda_r = L_j(r)/L_i(r)$ on $\operatorname{supp}(u_i)$ and $0$ elsewhere. Taking the $(p - 1)$-st power via Fermat's Little Theorem shows that the nonzero projection $u_i|_{\operatorname{supp}(u_j)}$ lies in $\operatorname{span}\{u_k : k \in I\}$. Meanwhile (2) for $(j, i)$ with $b_{ij} = 0$ expresses $b_{ji} u_i|_{\operatorname{supp}(u_j)}$ in $\operatorname{span}\{u_k : k \in \operatorname{class}(j) \setminus \{j\}\}$, contradicting row independence of $B$.

**Step 2 (All $b_{ji} = 0$).** For fixed $i$ and each $k \ne i$, Step 1 gives $b_{ki} L_k = (c_k b_{ki}) L_i$ with $c_k \ne 0$ whenever $b_{ki} \ne 0$. Substituting into (2) yields $2 \sum_{l \ne i} T_{iiikl} u_{lr} = -(c_k b_{ki}) u_{ir}$ on $\operatorname{supp}(u_i)$. Plugging this into $2 \times (3)$ yields $\sum_{k \ne i} (c_k b_{ki}) u_k = 0$ on $\operatorname{supp}(u_i)$, and off $\operatorname{supp}(u_i)$ every $k$ with $b_{ki} \ne 0$ already vanishes. Row independence of $B$ forces $b_{ki} = 0$ for all $k \ne i$.

**Step 3 (All $A_{ijk} = 0$).** Now (2) says $\sum_k T_{iiijk} B_{kr} = 0$ whenever $B_{ir} \ne 0$.
- Within any proportional-square class $P$ ($L_j = c L_i$), $w_l = T_{iiijl} + c T_{jjjil}$ vanishes for $l \notin P$ by (1) and kills every column $r \in \operatorname{supp}(u_i)$, hence $w = 0$ by row independence. Symmetry in $(j, k)$ plus antisymmetry in $(i, j)$ forces $T_{iiijk} = 0$ for all $i, j, k \in P$.
- Fix any 2D square-line $S_L = \{x : L_x \in \operatorname{span}(L_u, L_v)\}$ and define $H_i^L(r, t) = \sum_{j, k \in S_L} B_{jr} B_{kt} T_{iiijk}$. If $B_{ir} \ne 0$ and $B_{it} = 0$, splitting $j \in P$ vs. $j \in S_L \setminus P$ gives $H_i^L(r, t) = 0$ immediately. On $S_P \times S_P$ ($S_P = \{r : B_{ir} \ne 0\}$), the dual contraction $C(i, a, b) = \sum_{r, t \in S_P} M_{ra} M_{tb} H_i^L(r, t)$ ($M = B^{-1}$) vanishes for $a \notin P$ or $b \notin P$, is symmetric in $(a, b)$, and satisfies $C(i, a, b) + c C(a, i, b) = 0$ for $a \in P$, forcing $C(i, a, b) = 0$ and hence $H_i^L(r, t) = 0$ whenever $B_{ir} \ne 0$ or $B_{it} \ne 0$.
- Finally, summing (1) over $S_L^3$ yields the polarized cubic identity
  $$\sum_{i \in S_L} L_i(w) \big(B_{ir} H_i^L(t, h) + B_{it} H_i^L(r, h) + B_{ih} H_i^L(r, t)\big) = 0.$$
  For $B_{ir} = B_{it} = 0$: if any $j \in S_L \setminus P$ vanishes at $r$ or $t$, all $k \in S_L$ vanish there and $H_i^L(r, t) = 0$; otherwise every $j \in S_L \setminus P$ has $B_{jr} \ne 0$ and $B_{jt} \ne 0$, killing all $S_L \setminus P$ terms in the polarized sum and leaving $\sum_{j \in P} L_j(w) H_j^L(r, t) B_{jh} = 0$ for all $h$, hence $H_j^L(r, t) = 0$ by row independence.
- Inverting via $M = B^{-1}$ gives $T_{iiijk} = 0$ on every 2D square-line $S_L$, hence everywhere by (1). Since $6, 12 \in \mathbb{F}_p^\times$, all coefficients of $Q$ vanish. $\square$

**Theorem 3 (Main Uniform Theorem).** *For every prime $p \ge 5$, every dimension $0 \le n \le 7 \cdot 2^{p-4} - 2$, and every $M \in \mathrm{GL}_n(\mathbb{F}_p)$:*
1. $\operatorname{trunc}_p((\prod_{i=1}^n X_i)(\prod_{r=1}^n (MX)_r)) \ne 0$,
2. $\prod_{i=1}^n (1 - g^{e_i}) \prod_{r=1}^n (1 - g^{M_r}) \ne 0$ in $\mathbb{F}_p[\mathbb{F}_p^n]$,
3. *for every $c, d \in \mathbb{F}_p^n$, there exists $x \in \mathbb{F}_p^n$ with $x_i \ne c_i$ and $(Mx)_i \ne d_i$ for all $i$.*

**Proof.** Let $g_a$ be the minimum degree of a nonzero homogeneous squarefree-differential polynomial in $R_m$ (over any $m$) whose surviving monomials all have maximum exponent equal to $a$. By `base_case_a3` ($d \ge 5$) and Theorem 2 ($d \ne 5$), $g_3 \ge 6$. For $4 \le a \le p - 1$, Support Reduction plus Theorem 1 gives $g_a \ge 2 g_{a-1} + 1$, so by induction $g_a \ge 7 \cdot 2^{a-3} - 1$. At $a = p - 1$, any $M \in \mathrm{GL}_n(\mathbb{F}_p)$ failing (1) forces $n \ge g_{p-1} \ge 7 \cdot 2^{p-4} - 1$, contradicting $n \le 7 \cdot 2^{p-4} - 2$. Implications (1) $\Rightarrow$ (2) and (1) $\Rightarrow$ (3) follow by the truncated group-algebra isomorphism $X_i \mapsto 1 - g^{e_i}$ and Combinatorial Nullstellensatz reduction $X_i^p = X_i$. $\square$

---

## 6. Lean 4.36.0 Verification and Reproducibility

The formalization lives under [`formal/Publication/AlonJaegerTarsiUniform/`](../../formal/Publication/AlonJaegerTarsiUniform/):
- [`Spec.lean`](../../formal/Publication/AlonJaegerTarsiUniform/Spec.lean): standalone definitions `SatisfiesInhomAJT`, `twoBasisProd`, and `AlonJaegerTarsiUniform.statement`
- [`GeneralRigidity.lean`](../../formal/Publication/AlonJaegerTarsiUniform/GeneralRigidity.lean): truncated polynomial ring, support reduction, Theorem 1 (General Equality Rigidity), and group-ring / Combinatorial Nullstellensatz transfer lemmas
- [`Proof.lean`](../../formal/Publication/AlonJaegerTarsiUniform/Proof.lean): Theorem 2 (Capped Degree-5 Exclusion), induction (`exp_degree_lower_bound_7`), `trunc_leading_ne_zero_7exp`, and `AlonJaegerTarsiUniform.result : AlonJaegerTarsiUniform.statement`

To reproduce from the repository root with Lean `4.36.0`:
```bash
python3 -B formal/check.py
python3 -B formal/check_regressions.py
python3 -B .github/check_catalog.py
cd formal && lake env leanchecker -v Publication.AlonJaegerTarsiUniform.Spec
cd formal && lake env leanchecker -v Publication.AlonJaegerTarsiUniform.GeneralRigidity
cd formal && lake env leanchecker -v Publication.AlonJaegerTarsiUniform.Proof
```

---

## 7. Open Questions and Limitations

1. **Full AJT remains open** for arbitrary $n$ over every open prime $p \in \{5, 7, 11, \dots, 61, 79\}$.
2. **First open dimension at $p = 5$:** $n = 13$ for leading-degree nonvanishing (and $g_3 \ge 7$ vs. $g_3 = 6$ for capped degree-6 squarefree polynomials with max exponent $3$).
3. **Uncapped degree-5 question ($d_3 \ge 6$):** Any uncapped degree-5 squarefree-differential polynomial with all monomials having max exponent $\ge 3$ must have singular entrywise-cube matrix $B^{\circ 3}$ and at least one nonzero $X_i^4 X_j$ term; deciding whether such an example exists remains open.

---

## References

1. N. Alon and M. Tarsi, *A nowhere-zero point in linear mappings*, Combinatorica **9** (1989), 393–395.
2. F. Jaeger, *Problem*, in *Combinatorics*, Proc. 8th British Combinatorial Conference (1981).
3. Y. Yu, *The permanent rank of a matrix*, J. Combin. Theory Ser. A **85** (1999), 237–242.
4. J. Nagy and P. P. Pach, *The Alon–Jaeger–Tarsi conjecture via group ring identities*, arXiv:2305.00492 (2023).
5. B. Kisley and B. Shader, *Permanent rank and half-rank rigidity*, Communications in Optimization Theory **2025**, Article 49 (2025).
6. Z. Zeng, H. Liu, and K. Ratnavelu, *Closing the permanent-rank boundary for the Alon–Jaeger–Tarsi conjecture*, Preprints.org `202608.1194` (August 2026).
