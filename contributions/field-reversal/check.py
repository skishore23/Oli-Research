"""Exact finite test of FormalChem roadmap 104. Python standard library only."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")


def transpose(a):
    return tuple(zip(*a))


def mul(a, b):
    return tuple(tuple(sum(i * j for i, j in zip(x, y, strict=True))
                       for y in transpose(b)) for x in a)


def combine(*terms):
    return tuple(tuple(sum(c * a[i][j] for c, a in terms)
                       for j in range(len(row)))
                 for i, row in enumerate(terms[0][1]))


def identity(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def pairing(a, q):
    return combine((F(1, len(q)), mul(mul(a, q), transpose(a))))


def cross(m):
    return m[0][1], m[1][0]


def fmt(m):
    return "(" + ", ".join(map(str, cross(m))) + ")"


def check_data(q, a, rev, eps):
    n = len(q)
    pi = (F(1, n),) * n
    assert min(pi) > 0 and sum(pi) == 1
    for x in range(n):
        assert rev[rev[x]] == x and pi[rev[x]] == pi[x]
        assert sum(q[x]) == 0
        assert all(q[x][y] >= 0 for y in range(n) if x != y)
        assert sum(pi[y] * q[y][x] for y in range(n)) == 0
    for v, sign in zip(a, eps, strict=True):
        assert sign in (-1, 1) and sum(x * p for x, p in zip(v, pi, strict=True)) == 0
        assert all(v[rev[x]] == sign * v[x] for x in range(n))


def balanced(q, other, rev):
    # Uniform measure, so the weights cancel.
    return all(q[x][y] == other[rev[y]][rev[x]]
               for x, y in product(range(len(q)), repeat=2))


def at_log_two(q):
    """Use exact eigenprojectors for the concrete three-state generators."""
    eye = identity(3)
    zero = combine((0, eye))
    proj = {}
    for x in (0, -3, -6):
        p = eye
        for y in (0, -3, -6):
            if x != y:
                p = mul(p, combine((F(1, x - y), q), (F(-y, x - y), eye)))
        assert mul(q, p) == combine((x, p))
        assert p != zero
        proj[x] = p
    for x, y in product(proj, repeat=2):
        assert mul(proj[x], proj[y]) == (proj[x] if x == y else zero)
    assert combine(*[(1, p) for p in proj.values()]) == eye
    assert combine(*proj.items()) == q
    t = combine(*[(F(2) ** x, p) for x, p in proj.items()])
    ones = ((1, 1, 1),) * 3
    assert t == combine((F(45, 192), eye), (F(7, 192), q), (F(49, 192), ones))
    assert all(min(row) >= 0 and sum(row) == 1 for row in t)
    assert all(sum(col) == 1 for col in transpose(t))
    return t


E, O = (-2, 1, 1), (0, 1, -1)
A = (E, O)
R = (0, 2, 1)
eps = (1, -1)
Q = {1: ((-3, 3, 0), (2, -4, 2), (1, 1, -2)),
     -1: ((-3, 1, 2), (0, -2, 2), (3, 1, -4))}
Q[0] = combine((F(1, 2), Q[1]), (F(1, 2), Q[-1]))


def by_modes(q, b):
    """Diagonalize directly on functions of the state, without using projectors."""
    # Columns are eigenvectors in (E, O) coordinates, eigenvalues -3 and -6.
    v = ((1, 1), (-1, 1)) if b == 1 else ((1, 1), (3, -3))
    inv = ((F(1, 2), F(-1, 2)), (F(1, 2), F(1, 2))) if b == 1 else (
        (F(1, 2), F(1, 6)), (F(1, 2), F(-1, 6)))
    assert mul(v, inv) == identity(2)
    modes = mul(transpose(A), v)
    assert mul(q, modes) == mul(modes, ((-3, 0), (0, -6)))
    gram = ((2, 0), (0, F(2, 3)))
    assert pairing(A, identity(3)) == gram

    def evolve(x, y):
        return mul(mul(gram, v), mul(((x, 0), (0, y)), inv))

    return evolve(3, 6), evolve(F(1, 8), F(1, 64))


def rotate(m, sign):
    return ((m[0][0], sign * m[1][0]), (sign * m[0][1], m[1][1]))


def run():
    two = ((-1, 1), (1, -1))
    check_data(two, ((1, -1),), (0, 1), (1,))
    assert balanced(two, two, (0, 1))
    assert pairing(((1, -1),), two) == ((-2,),)
    print("two-state control: response 2")
    L, C = {}, {}
    for b, q in Q.items():
        check_data(q, A, R, eps)
        assert balanced(q, Q[-b], R)
        L[b] = combine((-1, pairing(A, q)))
        if b == 0:
            assert rotate(L[b], -1) == L[b]
            continue
        assert not balanced(q, q, R)
        C[b] = pairing(A, at_log_two(q))
        assert (L[b], C[b]) == by_modes(q, b)
        print(f"field {b:+d}: L(EO,OE)={fmt(L[b])} C(ln 2; EO,OE)={fmt(C[b])}")
    assert cross(L[1]) == (3, 1)
    assert cross(C[1]) == (F(-7, 64), F(-7, 192))
    for data in (L, C):
        for b in (1, -1):
            assert data[b] == rotate(data[-b], -1)
            for field, sign in ((b, -1), (-b, 1), (b, 1)):
                wrong = rotate(data[field], sign)
                assert all(x != y for x, y in zip(cross(data[b]), cross(wrong)))
    print("field omitted, parity omitted, both omitted: rejected in each direction")
    check_data(Q[1], A, (0, 1, 2), (1, 1))
    assert not balanced(Q[1], Q[1], (0, 1, 2))
    assert L[1] != transpose(L[1]) and C[1] != transpose(C[1])
    print("zero-field driven control: stationary, ordinary balance and symmetry fail")
    print("PASS")


if __name__ == "__main__":
    run()
