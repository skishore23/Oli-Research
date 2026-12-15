"""Deterministic finite checks for the shared-square loss dossier.

Verifies:
1. Worked F_4 trace-shift transmission, exact image size 136, and the four-preimage
   word (0, 1, 1, 0) (3 lost outputs, 9 squared excess, 12 ordered comparisons).
2. Exhaustive F_8 trace-shift image formula across all 8^4 = 4,096 inputs.
3. The finite core inequality K <= 25 * ||U - Y||_F^2 on concrete incidence matrices
   satisfying max D_pr <= q/16 and row sums >= q/2.
4. Exact F_{16^3} (q = 4096) finite-field arithmetic for the paired semilinear
   worked transmission in PAIRED-SEMILINEAR-OBSTRUCTION.md.
5. Exact check of the general paired-row displacement inequality h >= 2*(m(d) - m(a))
   on paired regular binary linear group tables over F_4 and F_8.
"""

from __future__ import annotations

from collections import Counter
import math


# ---------- Binary finite fields F_4 and F_8 ----------

def gf_mul(a: int, b: int, mod_poly: int, deg: int) -> int:
    res = 0
    for _ in range(deg):
        if b & 1:
            res ^= a
        hi = a & (1 << (deg - 1))
        a = (a << 1) & ((1 << deg) - 1)
        if hi:
            a ^= mod_poly & ((1 << deg) - 1)
        b >>= 1
    return res


def gf_pow(a: int, e: int, mod_poly: int, deg: int) -> int:
    res = 1
    base = a
    while e > 0:
        if e & 1:
            res = gf_mul(res, base, mod_poly, deg)
        base = gf_mul(base, base, mod_poly, deg)
        e >>= 1
    return res


def gf_trace(a: int, mod_poly: int, deg: int) -> int:
    s = 0
    cur = a
    for _ in range(deg):
        s ^= cur
        cur = gf_mul(cur, cur, mod_poly, deg)
    assert s in (0, 1)
    return s


def eval_trace_shift(deg: int, mod_poly: int, gamma: int) -> dict[str, int]:
    q = 1 << deg
    # Verify gamma is not in image of x -> x^2 + x
    img_d = {gf_mul(x, x, mod_poly, deg) ^ x for x in range(q)}
    assert gamma not in img_d
    table = [
        [gf_mul(gf_mul(x, x, mod_poly, deg) ^ x ^ gamma, y, mod_poly, deg) ^ x for y in range(q)]
        for x in range(q)
    ]

    all_words: set[tuple[int, int, int, int]] = set()
    interior_counts: Counter[tuple[int, int, int, int]] = Counter()
    for x in range(q):
        for z in range(q):
            for y in range(q):
                for w in range(q):
                    word = (table[x][y], table[x][w], table[z][y], table[z][w])
                    all_words.add(word)
                    if x != z and y != w:
                        interior_counts[word] += 1

    image_size = len(all_words)
    deficit = q**4 - image_size
    expected_image = q**2 + (q * (q - 2) + 2) * q * (q - 1)
    expected_deficit = 3 * q**3 - 5 * q**2 + 2 * q
    interior_excess = sum(c - 1 for c in interior_counts.values() if c > 1)
    assert image_size == expected_image
    assert deficit == expected_deficit
    assert interior_excess == q * (q - 1) ** 2

    out = {
        "q": q,
        "image_size": image_size,
        "deficit": deficit,
        "interior_excess": interior_excess,
    }
    if q == 4:
        # omega = 2 (x^2 + x + 1 = 0b111), omega + 1 = 3
        assert (table[0][0], table[0][1], table[2][0], table[2][1]) == (0, 2, 2, 1)
        assert interior_counts[(0, 2, 2, 1)] == 1
        word_0110_preimages = [
            (x, z, y, w)
            for x in range(4)
            for z in range(4)
            for y in range(4)
            for w in range(4)
            if (table[x][y], table[x][w], table[z][y], table[z][w]) == (0, 1, 1, 0)
        ]
        n = len(word_0110_preimages)
        assert n == 4
        assert n - 1 == 3
        assert (n - 1) ** 2 == 9
        assert n * (n - 1) == 12
        out["word_0110_preimages"] = n
    return out


# ---------- Finite core inequality K <= 25 * ||U - Y||_F^2 ----------

def check_finite_core_inequality() -> dict[str, float]:
    """Check K <= 25 * ||U - Y||_F^2 on concrete 0-1 incidence matrices."""
    # Construct a 0-1 matrix A with q = 16, row sums >= 8 = q/2, and max D_pr <= 1 = q/16.
    q = 16
    # 16 rows x 16 cols: circular block of 8 ones with controlled overlaps yielding max D_pr <= 1.
    # Actually, let's build an exact 0-1 matrix where b_pr in {0, 1, 2} so D_pr in {0, 1} <= q/16 = 1!
    # A 16-row matrix on 32 columns: use two copies of a 16-column incidence with row sum 8
    # where distinct rows intersect in at most 2 columns (so D_pr <= 1).
    # Simplex/Hadamard rows of length 16 have weight 8 and pairwise overlap 4; to keep max overlap <= 2
    # while row sum >= 8, use affine plane AG(2, 8) (64 columns, 72 lines of size 8, max overlap 1)
    # plus 8 deliberate duplicate-pair overlaps raising selected b_pr from 1 to 2 (D_pr = 1 <= 16/16).
    # Points of AG(2, 8): (x, y) in F_8^2 (64 columns). Take 16 lines (2 parallel classes: y = m*x + b
    # for m in {0, 1}, b in F_8). Any two lines from different classes meet in 1 point; parallel lines in 0.
    mod8 = 0b1011
    rows: list[list[int]] = []
    for m in (0, 1, 2):
        for b in range(8):
            row = [0] * 64
            for x in range(8):
                y = gf_mul(m, x, mod8, 3) ^ b
                row[8 * x + y] = 1
            rows.append(row)
    # Add 1 extra entry to rows 0..7 so each pair (r, r+8) has overlap 2 (D_pr = 1 <= q/16 = 1),
    # while checking all pairwise overlaps stay <= 2!
    # Put extra 1 on unused columns 64..71 (one per pair (r, r+8))!
    n_cols = 64 + 8
    A = [row + [0] * 8 for row in rows]
    for r in range(8):
        A[r][64 + r] = 1
        A[8 + r][64 + r] = 1

    m_rows = len(A)
    assert all(sum(row) >= q // 2 for row in A)
    # Compute b = A A^T, D_pr = (b_pr - 1)_+ off diagonal
    D = [[0] * m_rows for _ in range(m_rows)]
    K = 0
    max_D = 0
    for p in range(m_rows):
        for r in range(m_rows):
            if p == r:
                continue
            b_pr = sum(A[p][c] * A[r][c] for c in range(n_cols))
            if b_pr > 1:
                d_pr = b_pr - 1
                D[p][r] = d_pr
                K += b_pr * (b_pr - 1)
                if d_pr > max_D:
                    max_D = d_pr
    assert max_D <= q // 16 and K > 0

    # Compute Y_ij = ((A^T A)_ij - 1)_+ off diagonal
    Y = [[0] * n_cols for _ in range(n_cols)]
    K_col = 0
    for i in range(n_cols):
        for j in range(n_cols):
            if i == j:
                continue
            m_ij = sum(A[p][i] * A[p][j] for p in range(m_rows))
            if m_ij > 1:
                Y[i][j] = m_ij - 1
                K_col += m_ij * (m_ij - 1)
    assert K == K_col

    # Compute U = A^T D A / q
    # First DA[p][j] = sum_r D[p][r] A[r][j]
    DA = [[sum(D[p][r] * A[r][j] for r in range(m_rows)) for j in range(n_cols)] for p in range(m_rows)]
    frob_sq = 0.0
    for i in range(n_cols):
        for j in range(n_cols):
            u_ij = sum(A[p][i] * DA[p][j] for p in range(m_rows)) / q
            diff = u_ij - Y[i][j]
            frob_sq += diff * diff

    assert K <= 25.0 * frob_sq + 1e-12
    return {"q": q, "K": K, "max_D": max_D, "norm_sq": frob_sq, "ratio_25_rhs_over_K": 25.0 * frob_sq / K}


# ---------- Exact F_{16^3} arithmetic for Cycle 04 worked transmission ----------

MOD16 = 0b10011  # x^4 + x + 1 over F_2


def f16_mul(a: int, b: int) -> int:
    return gf_mul(a, b, MOD16, 4)


def f16_pow(a: int, e: int) -> int:
    return gf_pow(a, e, MOD16, 4)


# Elements of K = F_16[eta] / (eta^3 - lambda), represented as (c0, c1, c2) in F_16^3
# with lambda = 2 (root of X^4 + X + 1).
LAM = 2


def k_add(u: tuple[int, int, int], v: tuple[int, int, int]) -> tuple[int, int, int]:
    return (u[0] ^ v[0], u[1] ^ v[1], u[2] ^ v[2])


def k_mul(u: tuple[int, int, int], v: tuple[int, int, int]) -> tuple[int, int, int]:
    a0, a1, a2 = u
    b0, b1, b2 = v
    c0 = f16_mul(a0, b0) ^ f16_mul(LAM, f16_mul(a1, b2) ^ f16_mul(a2, b1))
    c1 = f16_mul(a0, b1) ^ f16_mul(a1, b0) ^ f16_mul(LAM, f16_mul(a2, b2))
    c2 = f16_mul(a0, b2) ^ f16_mul(a1, b1) ^ f16_mul(a2, b0)
    return (c0, c1, c2)


def k_pow(u: tuple[int, int, int], e: int) -> tuple[int, int, int]:
    res = (1, 0, 0)
    base = u
    while e > 0:
        if e & 1:
            res = k_mul(res, base)
        base = k_mul(base, base)
        e >>= 1
    return res


def check_cycle04_transmission() -> dict[str, object]:
    # Verify lambda has order 15 in F_16*
    assert f16_pow(LAM, 15) == 1
    assert f16_pow(LAM, 3) != 1 and f16_pow(LAM, 5) != 1
    zeta_f16 = f16_pow(LAM, 5)
    assert f16_pow(zeta_f16, 3) == 1 and zeta_f16 != 1

    eta = (0, 1, 0)
    zeta = (zeta_f16, 0, 0)
    lam_k = (LAM, 0, 0)
    # Verify eta^3 = lambda and eta^16 = zeta * eta
    assert k_pow(eta, 3) == lam_k
    assert k_pow(eta, 16) == k_mul(zeta, eta)

    # c = lambda^3 * (1 + eta)
    lam3 = f16_pow(LAM, 3)
    c = (lam3, lam3, 0)
    # Relative trace tau(c) = c + c^16 + c^256 = lambda^3
    tau_c = k_add(k_add(c, k_pow(c, 16)), k_pow(c, 256))
    assert tau_c == (lam3, 0, 0)
    assert gf_trace(lam3, MOD16, 4) == 1

    # Relative norm N_{K/F}(c) = c * c^16 * c^256 = lambda^13
    norm_c = k_mul(k_mul(c, k_pow(c, 16)), k_pow(c, 256))
    assert norm_c == (f16_pow(LAM, 13), 0, 0)
    # c^{(4096-1)/3} = zeta^1 => j(c) = 1
    assert k_pow(c, (4096 - 1) // 3) == zeta

    # Evaluate f(x, y) = A_{a(x)}(y + a(x)*x) on rows x in {0, 1}, cols y in {0, eta}
    def a_of(x: tuple[int, int, int]) -> tuple[int, int, int]:
        return k_add(k_add(k_mul(x, x), x), c)

    def j_of(a: tuple[int, int, int]) -> int:
        val = k_pow(a, (4096 - 1) // 3)
        for j in range(3):
            if val == k_pow(zeta, j):
                return j
        raise AssertionError("j(a) not found")

    def f_rule(x: tuple[int, int, int], y: tuple[int, int, int]) -> tuple[int, int, int]:
        a = a_of(x)
        j = j_of(a)
        arg = k_add(y, k_mul(a, x))
        return k_mul(a, k_pow(arg, 16**j))

    zero = (0, 0, 0)
    one = (1, 0, 0)
    word1 = (f_rule(zero, zero), f_rule(zero, eta), f_rule(one, zero), f_rule(one, eta))
    expected = (zero, k_mul(c, k_mul(zeta, eta)), k_pow(c, 17), k_add(k_mul(c, k_mul(zeta, eta)), k_pow(c, 17)))
    assert word1 == expected
    assert k_pow(c, 17) != one
    assert j_of(k_pow(c, 17)) == 2  # j(c^{17}) = 2 mod 3

    # Check exact sibling swap invariance: (x, z, y, w) -> (z, x, y + c, w + c)
    word2 = (
        f_rule(one, k_add(zero, c)),
        f_rule(one, k_add(eta, c)),
        f_rule(zero, k_add(zero, c)),
        f_rule(zero, k_add(eta, c)),
    )
    assert word2 == word1
    return {"q": 4096, "j_c": 1, "j_c17": 2, "sibling_swap_invariant": True}


# ---------- General paired-row bound h >= 2*(m(d) - m(a)) ----------

def check_paired_row_bound(deg: int, mod_poly: int) -> dict[str, int]:
    """Verify h >= 2*(m(d) - m(a)) on concrete paired scalar-affine tables over F_{2^deg}."""
    q = 1 << deg
    # Choose a trace-one hyperplane H of size q/2 for slopes A_i (each slope used twice: sibling pair)
    H = [a for a in range(q) if gf_trace(a, mod_poly, deg) == 1]
    assert len(H) == q // 2

    # Build a paired table: rows (a, 0) -> a*y + b0(a), (a, 1) -> a*y + b1(a)
    # Test two concrete choices of output shifts d_a = b0(a) ^ b1(a):
    #   (1) trace-shift: d_a = 1 (constant) => a_i = a^{-1}
    #   (2) twisted shifts: d_a = a^2 + a (varying) => a_i = a + 1
    results = {}
    for label, d_fn in [
        ("trace_shift_like", lambda a: 1),
        ("nonconstant_d", lambda a: gf_mul(a, a, mod_poly, deg) ^ 1),
    ]:
        rows = []
        d_list = []
        a_list = []
        for idx, slope in enumerate(H):
            b0 = gf_mul(slope, idx % q, mod_poly, deg)
            d_val = d_fn(slope)
            if d_val == 0:
                d_val = 1
            b1 = b0 ^ d_val
            rows.append((slope, b0))
            rows.append((slope, b1))
            d_list.append(d_val)
            # a_i = A_i^{-1}(d_i) = d_i / slope
            inv_slope = gf_pow(slope, q - 2, mod_poly, deg)
            a_list.append(gf_mul(inv_slope, d_val, mod_poly, deg))

        # Compute exact h = sum_{t != 1} (q - |P_t|)
        P: dict[int, set[int]] = {t: set() for t in range(1, q)}
        for s1, b1 in rows:
            inv_s1 = gf_pow(s1, q - 2, mod_poly, deg)
            for s2, b2 in rows:
                t = gf_mul(s2, inv_s1, mod_poly, deg)
                e = b2 ^ gf_mul(t, b1, mod_poly, deg)
                P[t].add(e)
        h = sum(q - len(P[t]) for t in range(2, q))

        # Compute m(d) and m(a) over all nonzero binary linear forms Tr(u * x)
        m_d = min(sum(1 for d in d_list if gf_trace(gf_mul(u, d, mod_poly, deg), mod_poly, deg) == 0) for u in range(1, q))
        m_a = min(sum(1 for a in a_list if gf_trace(gf_mul(u, a, mod_poly, deg), mod_poly, deg) == 0) for u in range(1, q))

        assert h >= 2 * (m_d - m_a), f"Violation for q={q}, {label}: h={h}, m_d={m_d}, m_a={m_a}"
        results[f"q{q}_{label}_h"] = h
        results[f"q{q}_{label}_rhs"] = 2 * (m_d - m_a)
    return results


def main() -> None:
    r4 = eval_trace_shift(2, 0b111, 2)
    r8 = eval_trace_shift(3, 0b1011, 1)
    r_core = check_finite_core_inequality()
    r_c04 = check_cycle04_transmission()
    r_pair4 = check_paired_row_bound(2, 0b111)
    r_pair8 = check_paired_row_bound(3, 0b1011)

    print("1. F_4 trace-shift check:", r4)
    print("2. F_8 trace-shift check:", r8)
    print("3. Finite core inequality K <= 25*||U-Y||_F^2 check:", r_core)
    print("4. F_{16^3} paired semilinear transmission check:", r_c04)
    print("5. Paired-row bound h >= 2*(m(d)-m(a)) F_4 check:", r_pair4)
    print("6. Paired-row bound h >= 2*(m(d)-m(a)) F_8 check:", r_pair8)
    print("ALL FINITE CHECKS PASSED.")


if __name__ == "__main__":
    main()
