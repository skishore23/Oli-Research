# Conjecture: Unconditional $q^{5/2}$ interior loss lower bound for shared-table squares

> **Research manuscript for review.** The arguments below are paper proofs
> with an independent internal rederivation and finite executable checks.
> Formal Lean verification, external peer review, and priority determination
> remain pending.

Four senders apply the same function $f:[q]^2\to[q]$ to their own row and
column labels, producing the ordered square
$T_f(x,z,y,w)=(f(x,y),f(x,w),f(z,y),f(z,w))$. All four labels vary
independently, including repeated rows or columns. Write
$D(q)=\max_f |\operatorname{im}T_f|$ and $\Delta_f=q^4-|\operatorname{im}T_f|$.

In $\mathbb F_4=\{0,1,\omega,\omega+1\}$ ($\omega^2=\omega+1$), the
trace-shift table $f(x,y)=(x^2+x+\omega)y+x$ maps $(x,z,y,w)=(0,\omega,0,1)$
uniquely to $(0,\omega,\omega,1)$, giving 136 distinct outputs out of 256.
By contrast, the word $(0,1,1,0)$ has four valid preimages—one for each
$x\in\mathbb F_4$ with $z=x+1$—so the receiver can recover at most one of
them. That single repeated word costs **3 lost outputs**, **9 units of
squared excess**, and **12 ordered comparisons** of distinct witnesses.
Keeping actual lost outputs separate from ordered comparisons is the central
obstruction in the unrestricted problem.

## Proposed unconditional lower bound

Let $I=\{(x,z,y,w):x\ne z,\ y\ne w\}$ be the interior inputs and
$E=|I|-|T_f(I)|$ the interior loss. Exterior inputs contribute at most
$2q^2-q$ distinct words, so $2q^3-3q^2+q+E\le \Delta_f\le 2q^3-q^2+E$.
Along binary fields $q=2^m$, the elementary exterior bound and the
[trace-shift construction](../shared-function-term-coding/TRACE-SHIFT.md)
give

$$
2\ \le\ \liminf_{m\to\infty}\frac{q^4-D(q)}{q^3}\ \le\ 3.
$$

The [manuscript](MANUSCRIPT.md) proposes an unconditional lower-order bound
valid for **every** sufficiently large alphabet $q$ and **every** shared
table $f:[q]^2\to[q]$, with no symmetry, permutation, or algebraic
restriction:

$$
E\ \ge\ c_* q^{5/2},\qquad
q^4-D(q)\ \ge\ 2q^3-3q^2+q+c_* q^{5/2}
$$

for an absolute constant $c_*>0$. The proof orients the table by its smaller
ordered repeat count, deletes a small reversal-invariant set of diagonal and
atypical column signatures, and compares a reversal-equivariant spectral
projection with the incidence excess matrix while keeping individual squared
summands outside multi-intersection pairs (isolated finite inequality:
$K\le 25\|U-Y\|_F^2$ whenever $\max D_{pr}\le q/16$ and all retained row
sums are at least $q/2$).

A [separate internal verification](COORDINATOR-VERIFICATION.md) rederives
the $E\ge c_* q^{5/2}$ bound directly using a middle-spectrum remainder
estimate that bypasses the truncated inverse expansion and eliminates the
second lower omission count at this scale.

**Important scope limit.** Dividing $c_* q^{5/2}$ by $q^3$ yields
$c_*/\sqrt q\to 0$, so **the unrestricted leading cubic interval remains
$[2,3]$**. Neither endpoint of $[2,3]$ has been improved.

## Paired semilinear construction test and general obstruction

To test the upper endpoint directly, Oli also analyzed a paired
noncommuting semilinear rule over $q=s^n$ ($n=2^k-1$, $s=2^{2k}$, $k\ge 2$),
$f(x,y)=A_{a(x)}(y+a(x)x)$ with $a(x)=x^2+x+c$ and
$A_a(y)=a y^{s^{j(a)}}$ ([construction and obstruction](PAIRED-SEMILINEAR-OBSTRUCTION.md)).
Although it creates $q/2$ distinct new translation shifts missing from trace
shift, it loses $h\ge q/2-q/n-2(n-1)q/s$ previously unique nontranslation
blocks, forcing $\Delta_f\ge (3-o(1))q^3$.

The independent check of that obstruction extracts a general bound for any
paired regular binary linear group with sibling output shifts $d_i$ and
input shifts $a_i=A_i^{-1}d_i$:

$$
h\ \ge\ 2\big(m(d)-m(a)\big),
$$

where $m(\cdot)$ is the minimum number of shifts annihilated by a nonzero
binary linear form. Any paired-slope design whose input shifts lie on a
trace-one hyperplane ($m(a)=0$) while its output shifts remain unbiased
($m(d)\approx q/4$) cannot yield a fixed cubic saving below three. This
obstruction does not restrict non-paired, non-regular, or non-permutation
tables.

## Files in this dossier

- [MANUSCRIPT.md](MANUSCRIPT.md): Self-contained paper proof of $E\ge c_* q^{5/2}$ plus a clearly separated summary of conditional small-loss consequences (§8) and limitations (§9).
- [COORDINATOR-VERIFICATION.md](COORDINATOR-VERIFICATION.md): Separate internal derivation of $E\ge c_* q^{5/2}$ using a direct middle-spectrum remainder.
- [PAIRED-SEMILINEAR-OBSTRUCTION.md](PAIRED-SEMILINEAR-OBSTRUCTION.md): The noncommuting semilinear table test over $\mathbb F_{s^n}$, its decisive obstruction, and the general paired-row displacement bound $h\ge 2(m(d)-m(a))$.
- [verify_examples.py](verify_examples.py): Zero-dependency Python 3 checks of the worked examples and finite inequalities.

## Finite checks and reproduction

```sh
python3 -B verify_examples.py
```

The script exhaustively checks:
1. The $\mathbb F_4$ trace-shift table (136 outputs, deficit 120, interior excess $E=36$, and exact preimage set of $(0,1,1,0)$ with 4 preimages, 3 lost outputs, 9 squared excess, and 12 ordered comparisons).
2. The $\mathbb F_8$ trace-shift table over all $8^4=4{,}096$ ordered inputs (2,864 outputs, deficit 1,232, $E=392$).
3. The finite core inequality $K\le 25\|U-Y\|_F^2$ on concrete incidence matrices meeting $\max D_{pr}\le q/16$ and minimum row sum $q/2$.
4. The $\mathbb F_{16^3}$ ($q=4{,}096$) worked transmission from the paired semilinear rule (exact field arithmetic confirming $|\lambda|=15$, $\eta^{16}=\zeta\eta$, $\operatorname{Tr}(c)=1$, $j(c)=1$, $c^{17}\ne 1$, all four reports, and sibling swap invariance).
5. The general paired-row bound $h\ge 2(m(d)-m(a))$ verified directly on paired regular binary linear group tables over $\mathbb F_4$ and $\mathbb F_8$.

## Review status and attribution

- **Verification status:** Paper proofs with separate internal rederivation and finite executable checks only. No Lean formalization, external peer review, or priority claim is asserted.
- **Relation to other dossiers:** Complements the finite exact optimum [$D_5=401$](../shared-function-term-coding/EXACT-D5.md), the [trace-shift construction](../shared-function-term-coding/TRACE-SHIFT.md), the [symmetric-table deficit](../symmetric-square-deficit/README.md), and the [semilinear cubic gap](../semilinear-square-image-gap/README.md).
- **Attribution:** Generated and refined by Oli (`gpt-6.3-astra`) with contract, scope checks, and separate internal verification by the Oli research coordinator under human direction. No claim of comparative architecture, learning, or commercial advantage follows from this dossier.
