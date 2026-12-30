#!/usr/bin/env python3
"""Finite checks for exact distance preservers in weighted directed graphs.

Run with assertions enabled. All comparisons use integer or rational arithmetic.
The incidence examples test conservation of arc loads on abstract walks.
"""

import sys
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import isqrt
from random import Random

if not __debug__:
    sys.exit("Assertions must be enabled")
SEED = 20261228
rng = Random(SEED)
Z, O = Q(0), Q(1)


def subsets(n):
    for bits in range(1 << n):
        yield tuple(i for i in range(n) if bits >> i & 1)


def normal(w):
    return [Q(x, sum(w)) for x in w]


def randlaw(n):
    return normal([rng.randint(1, 16) for _ in range(n)])


def mass(q, A):
    return sum((q[i] for i in A), Z)


def parameters():
    # Huge dyadics are represented by their *negative binary exponents*.
    e, M = 280, 1 << 1142
    S = 300 * (M + 1)
    d = 24 * S
    assert e * M < S - 1 and 7 * S - 6 >= e + 1  # eta^M > 2s, 64s^7 <= eta/2
    assert 7 * S - 15 >= 4 * e + 3  # clipping error <= eta^4/8
    assert 1142 - 4 * e - 3 > 14
    assert d - 3 >= 16 * S and d > 10  # 5 delta <= s^16
    # n^{-delta/16} <= delta/16; implications by exponents.
    assert 2 * (d + 4) - 1 > S and d + 4 > d  # qmax < s, 1/R < delta
    assert Q(1, 4) * (1 + Q(1, 16)) < 1  # discard <= delta/4 suffices
    assert 258 + 2 - e == -20
    assert (1 - Q(1, 512)) ** 2 > Q(3, 4)
    assert 2 * 511**512 < 512**512
    assert Q(1, 8) ** 2 / 2 == Q(1, 128) and Q(1, 128) / 4 == Q(1, 512)
    assert Q(4, 1) * 2**256 == 2**258
    assert Q(512 * 512, 2**25) == Q(1, 128) < Q(1, 32)
    assert 2 * 8 * Q(1, 128) == Q(1, 8)
    assert -27 + 2048 * (Q(1, 16) - Q(1, 128)) >= 5
    assert Q(1, 256) + Q(1, 16) <= Q(1, 8)
    assert Q(1, 2) + Q(1, 8) + Q(1, 4) == Q(7, 8)
    assert Q(9, 10) - Q(1, 2) - Q(1, 8) >= Q(1, 4)
    for j in range(100001):
        assert 4 * 4 - (256 + j) + 8 * (26 + j // 512) <= -8 * 4
        assert 2 * (j // 512) <= Q(j, 4)
    for n in [1, 2, 3, 4, 17, 255, 256, 257, 2**2048, 2**2048 + 1, 10**2000]:
        J = (n**4 - 1).bit_length()
        assert 2**J >= n**4 and (not J or 2 ** (J - 1) < n**4)
        if n >= 2**2048:
            assert 2 ** (128 * (J // 512 - 1)) <= n
    # Check powers of n with p=n^x. After clearing positive denominators
    # the identities below are polynomials of degree <=2 in each variable.
    for x, delta in product(
        [Q(i, 8) for i in range(4, 13)], [Z, Q(1, 1024), Q(1, 256), Q(1, 64), Q(1, 32)]
    ):
        D = 1 - x / 2
        k, h = 2 + delta, 2 - delta
        t = (D - Q(1, 8)) * delta
        assert D >= Q(1, 4) and t >= delta / 8
        assert (1 - x) * delta - t <= -delta / 8
        assert -x * delta - 2 + 2 * delta >= -2
        assert D * k - 2 == -x * delta + D * h - 2 + 2 * delta
        assert (1 - 1 / k) * x + (2 + t) / k == 1 + x / 2 - delta / (8 * k)
        assert D * (1 - h) + delta * x + 2 - 2 * delta + t == 1 + x / 2 - delta / 8
        assert delta / (8 * k) >= delta / 24 and x <= 1 + x / 2 - delta / 24
        assert (2 - 2 * delta) / k >= Q(9, 10)
        assert (
            1 + x / 2 - delta / 24 - (Q(5, 6) + 2 * x / 3) == (1 - x) / 6 - delta / 24
        )
    # Check the constants in the small-set split by clearing powers.
    assert 2**10 * 4**9 <= 8**10
    assert 4 * Q(1, 4) <= 3 and 4 * Q(1, 8) == Q(1, 2)
    assert 16**4 * (2 ** (8 * 26)) <= 2 ** (256 - 4 * 8)
    assert 511 * 512 < 512**2
    # Test the two pointwise power errors at delta = 1/32, with x=y^32.
    for j in range(1001):
        y = Q(j, 1000)
        assert 0 <= y**64 - y**65 <= Q(1, 32)
        assert 0 <= y**62 - y**64 <= Q(2, 32)
    for x, b in product([Q(i, 20) for i in range(21)], repeat=2):
        assert (1 - b) * x * x + b * (1 - x) ** 2 - b * (1 - b) == (x - b) ** 2
    print("PASS  parameter exponents, decay, clipping, moment and size inequalities")


def lex_paths(n, edges):
    # Exhaustive simple paths, including empty paths, with edge IDs.
    out = [[] for _ in range(n)]
    for j, (u, v, w) in enumerate(edges):
        out[u].append((v, w, j))
    ans = {}
    for src in range(n):

        def walk(v, seen, c, path, src=src):
            pair = (src, v)
            if pair in ans:
                assert ans[pair][0] != c
            if pair not in ans or c < ans[pair][0]:
                ans[pair] = (c, path)
            for y, w, j in out[v]:
                if not (seen >> y) & 1:
                    walk(
                        y,
                        seen | (1 << y),
                        (c[0] + w, c[1] + 1, c[2] + (1 << j)),
                        path + (j,),
                    )

        walk(src, 1 << src, (0, 0, 0), ())
    return ans


def distances(n, edges, unreachable):
    a = [[0 if i == j else unreachable for j in range(n)] for i in range(n)]
    for u, v, w in edges:
        a[u][v] = min(a[u][v], w)
    for k, i, j in product(range(n), repeat=3):
        a[i][j] = min(a[i][j], a[i][k] + a[k][j])
    return a


def check_graph(n, edges, pairs):
    best = lex_paths(n, edges)
    # One sentinel for all subgraphs, larger than any simple path length.
    unreachable = 1 + sum(w for _, _, w in edges)
    dist = distances(n, edges, unreachable)
    for (u, v), (c, path) in best.items():
        assert c[0] == dist[u][v]
        for i, j in combinations(range(len(path) + 1), 2):
            assert best[edges[path[i]][0], edges[path[j - 1]][1]][1] == path[i:j]
    used = set()
    records = []
    ordered = set()
    for pair in pairs:
        path = best.get(pair, (None, ()))[1]
        seq = tuple(edges[e][1] for e in path if e not in used)
        used.update(path)
        assert len(set(seq)) == len(seq)
        for xy in combinations(seq, 2):
            assert xy not in ordered
            ordered.add(xy)
        records.append(seq)
    assert sum(map(len, records)) == len(used)
    sub = distances(n, [edges[e] for e in used], unreachable)
    assert all(dist[i][j] == sub[i][j] for i, j in pairs)
    both = used.union(e for i, j in pairs for e in best.get((j, i), (None, ()))[1])
    rt = distances(n, [edges[e] for e in both], unreachable)
    assert all((dist[i][j], dist[j][i]) == (rt[i][j], rt[j][i]) for i, j in pairs)
    for U in subsets(n):
        r = [sum(v in U for v in seq) for seq in records]
        assert sum(x * (x - 1) // 2 for x in r) <= len(U) * (len(U) - 1)
        assert sum(x * x for x in r if x >= 2) <= 4 * len(U) ** 2
    return records


def graphs():
    counts = []
    for n, choices in [(3, 4), (4, 2)]:
        arcs = list(permutations(range(n), 2))
        pairs = list(product(range(n), repeat=2))
        count = 0
        for pattern in product(range(choices), repeat=len(arcs)):
            ed = [
                (u, v, z - 1 if n == 3 else (2 * u + v + count) % 3)
                for (u, v), z in zip(arcs, pattern)
                if z
            ]
            rng.shuffle(pairs)
            check_graph(n, ed, pairs)
            count += 1
        counts.append(count)
    for t in range(160):
        n = rng.randrange(2, 9)
        ed = [
            (rng.randrange(n), rng.randrange(n), rng.randrange(4))
            for _ in range(2 * n + 5)
        ]
        pairs = [
            (rng.randrange(n), rng.randrange(n))
            for _ in range(rng.randrange(n * n + 1))
        ]
        check_graph(n, ed, pairs)
    # Reversed intersections, parallel ties, loops, and unreachability.
    path = [(i, i + 1, 0) for i in range(5)]
    ed = path + [(v, u, 0) for u, v, _ in path] + path + [(1, 1, 0)]
    r = check_graph(7, ed, [(0, 5), (5, 0), (1, 1), (0, 6), (5, 0)])
    assert r == [(1, 2, 3, 4, 5), (4, 3, 2, 1, 0), (), (), ()]
    print(
        "PASS  graphs:",
        counts[0],
        "ternary-weight/absent 3-vertex graphs,",
        counts[1],
        "4-vertex supports, 160 sampled multigraphs, reversed paths and roundtrips",
    )


def floor_root32(n):
    """Floor the nonnegative 32nd root using exact integer square roots."""
    for _ in range(5):
        n = isqrt(n)
    return n


@lru_cache(None)
def root_bounds(x, bits):
    """Bracket 2**bits times x**(1/32) by integers and certify both ends."""
    a = x.numerator << (32 * bits)
    b = x.denominator
    lo = floor_root32(a // b)
    hi = lo if b * lo**32 == a else lo + 1
    assert b * lo**32 <= a <= b * hi**32
    return lo, hi


def bounds(powers, bits):
    lower = upper = 0
    for x in powers:
        lo, hi = root_bounds(x, bits)
        lower += lo
        upper += hi
    return lower, upper


def equal_radicals(left, right):
    """Certify cancellation by grouping rational multiples of a common root.

    A zero coefficient in every group proves equality. A nonzero coefficient
    proves nothing here, so the caller must refine the intervals in that case.
    """
    coeff = Counter()
    for powers, sign in ((left, 1), (right, -1)):
        for x in powers:
            if not x:
                continue
            for base in coeff:
                ratio = x / base
                a = floor_root32(ratio.numerator)
                b = floor_root32(ratio.denominator)
                if a**32 == ratio.numerator and b**32 == ratio.denominator:
                    coeff[base] += sign * Q(a, b)
                    break
            else:
                coeff[x] = Q(sign)
    return all(c == 0 for c in coeff.values())


def compare_sums(left, right):
    """Compare sums of real 32nd roots of nonnegative rationals, or fail."""
    for bits in (80, 160, 320, 640):
        lo_l, hi_l = bounds(left, bits)
        lo_r, hi_r = bounds(right, bits)
        if hi_l < lo_r:
            return -1
        if lo_l > hi_r:
            return 1
        if bits == 80 and equal_radicals(left, right):
            return 0
    raise ArithmeticError("Unresolved radical comparison")


def weight32(r, u, p):
    # The 32nd power of the weight at delta = 1/32.
    if r < 2:
        return Z
    return min(Q(r**65, u**64), Q(r**63, p * u**62))


# A fixed corpus independent of the random stream used in the graph tests.
# Each tuple is one family of lists on six vertices. Bit v marks vertex v.
# Only incidences matter for these tests, so the order within a list is omitted.
FAMILIES = (
    (30, 55, 61, 32, 35, 15, 8, 12, 26),
    (0, 32, 41, 63, 43, 0, 61, 43, 0, 20, 0, 58),
    (3, 57, 0, 63, 29, 2, 4, 5, 27, 16),
    (63, 57, 15, 58, 54, 39, 0),
    (63, 45, 58, 31, 44, 39, 58, 63, 50),
    (8, 0, 34, 26, 63, 63),
    (18, 61, 46, 0, 0, 0, 24),
    (60, 55, 59, 0, 1, 63, 30, 2),
    (63, 63, 16, 6, 39, 61, 0, 63),
    (29, 62, 0, 0, 61, 17, 60, 63, 32, 63, 56, 55),
    (41, 61, 0, 28, 0, 29, 8),
    (10, 8, 55, 53, 9, 8, 44, 0, 48, 1, 28, 63),
    (0, 20, 30, 62, 16, 54, 58, 59, 0, 0, 0, 43),
    (3, 18, 40, 16, 50, 63, 37),
    (1, 24, 0),
    (18, 0, 32, 63, 8, 2, 42, 0, 63),
    (26, 36, 58, 53, 9, 61),
    (4, 47, 55, 63, 29, 0, 16, 0, 63, 36, 63, 45),
    (61, 62, 63, 52, 58),
    (63, 43, 10, 6),
    (63, 0, 63, 17, 10, 10, 1, 63),
    (12, 55, 4, 16, 21, 4, 24, 0, 33, 6, 63),
    (19, 62, 39, 47, 15, 0, 63, 63),
    (63, 63, 63, 15, 0, 1, 48, 0),
    (63, 36, 17, 57, 28, 37, 4, 32, 63, 16, 0, 1),
    (0, 48, 0),
    (38, 0, 58, 63, 63, 28, 0, 50),
    (19, 22, 43, 63, 37, 46, 26, 45, 0, 63, 63, 10),
    (55, 1, 0, 48, 16, 27, 0, 45),
    (3, 0, 14, 62, 50),
    (63, 31, 62, 63, 29),
    (33, 12, 50, 32, 40),
    (59, 1, 3, 31, 30),
    (8, 24, 8, 19, 11, 63, 48, 63),
    (3, 6, 54, 62, 46, 63),
    (0, 0, 46, 2, 0, 34, 61, 43, 63, 63, 0),
    (47, 2, 63, 62, 18, 16, 46, 0, 6, 58, 62),
    (48, 16, 16, 13, 6, 0, 59, 61, 63),
    (0, 31, 56, 3, 54, 60, 53, 17, 18),
    (5, 31, 32, 0),
)


def finite_weights():
    tested = 0
    for p in (1, 3, 9, 32, 80):
        for u in range(2, 18):
            for r in range(2, u + 1):
                w = weight32(r, u, p)
                assert w <= Q(u, p) and w <= Q(r**65, u**64)
                assert (w == Q(r**65, u**64)) == (p * r * r <= u * u)
                for v in range(1, u + 1):
                    for t in range(max(2, r + v - u), min(v, r) + 1):
                        assert weight32(t, v, p) * Q(v, u) ** 62 >= w * Q(t, r) ** 65
                        tested += 1
    assert tested == 19380
    print("PASS ", tested, "exact restriction inequalities at delta = 1/32")

    # Exercise a nontrivial exact tie and two gaps too small for 80 bits.
    assert compare_sums((Q(3), Q(3)), (Q(3 * 2**32),)) == 0
    near = (O + Q(1, 2**120),)
    assert compare_sums(near, (O,)) == 1
    assert compare_sums((O,), near) == -1

    maxima = competitors = ties = restrictions = equalities = 0
    for masks in FAMILIES:
        lists = [{v for v in range(6) if mask >> v & 1} for mask in masks]
        p = len(lists)
        powers = {
            U: tuple(weight32(len(A.intersection(U)), len(U), p) for A in lists)
            for U in subsets(6)
            if U
        }
        # Lower bounds only nominate a candidate. Check all competing sums
        # with outward rounding, including ties at the maximum.
        U = max(powers, key=lambda V: bounds(powers[V], 80)[0])
        winner = powers[U]
        assert any(winner)
        for V, other in powers.items():
            if V == U:
                continue
            order = compare_sums(other, winner)
            assert order <= 0, (masks, V, U)
            competitors += 1
            ties += int(order == 0)
        maxima += 1

        # For every B inside U, certify sum W_i(U) f_i(B)^k <=
        # F(U) beta^(2-2 delta), summing on the left only when r_i(B)>=2.
        # Form each product under one root before computing any bounds.
        for indices in subsets(len(U)):
            B = {U[i] for i in indices}
            left = tuple(
                w * Q(len(A & B), len(A.intersection(U))) ** 65
                for A, w in zip(lists, winner)
                if len(A & B) >= 2
            )
            right = tuple(w * Q(len(B), len(U)) ** 62 for w in winner)
            order = compare_sums(left, right)
            assert order <= 0, (masks, U, B)
            restrictions += 1
            equalities += int(order == 0)
    assert (maxima, competitors, restrictions) == (40, 2480, 232)
    assert (ties, equalities) == (20, 80)
    print(
        f"PASS  {maxima} certified maximizers, {competitors} competitors ({ties} exact ties), "
        f"{restrictions} certified restrictions ({equalities} equalities)"
    )


def geometry():
    # Count times (ell-1/2)/r in [a,b), including ties at either endpoint.
    windows = [0, 4, 24, 28]  # units 1/32
    for r in list(range(1, 301)) + [1024, 2049, 99991, 2**120 + 1]:

        def upto(t, r=r):
            return (2 * r * t + 31) // 64

        assert upto(0) == 0 and upto(32) == r
        if r <= 300:
            for t in range(33):
                assert upto(t) == sum(
                    32 * (2 * ell - 1) < 2 * r * t for ell in range(1, r + 1)
                )
        for a, b in combinations(range(33), 2):
            assert abs(32 * (upto(b) - upto(a)) - r * (b - a)) <= 32
        if r >= 32:
            for t in windows:
                assert 32 * (upto(t + 3) - upto(t + 1)) >= r
            assert upto(24) - upto(8) > 0
    print("PASS  half-open local-time intervals, center sizes and gap")


def mix(q, P):
    return [sum(x * y for x, y in zip(q, col)) for col in zip(*P)]


def mul(A, B):
    return [mix(row, B) for row in A]


def samples(n, u, positive=False):
    if positive:
        return [randlaw(u) for _ in range(n)]
    return [
        normal([int(j in A) for j in range(u)])
        for A in [rng.sample(range(u), rng.randrange(1, u + 1)) for i in range(n)]
    ]


def norm2(q, x):
    return sum(p * a * a for p, a in zip(q, x))


def switch(q, P):
    n = len(q)
    d = mix(q, P)
    X = range(n)
    K = [
        [sum((x * y * q[j] / z for x, y, z in zip(P[i], P[j], d) if z), Z) for j in X]
        for i in X
    ]
    assert mix(q, K) == q and all(sum(row) == 1 for row in K)
    assert all(q[i] * K[i][j] == q[j] * K[j][i] >= 0 for i, j in product(X, repeat=2))
    return K


def selection_and_deletion():
    # Arbitrary finite clipping thresholds, including actual clipping.
    clips = splits = 0
    for _ in range(60):
        n, u = 5, 7
        q = randlaw(n)
        P = samples(n, u)
        w = mix(q, P)
        for A in subsets(n):
            if not A or len(A) == n:
                continue
            B = [i for i in range(n) if i not in A]
            a = mass(q, A)
            x, y = [mix(normal([q[i] for i in T]), [P[i] for i in T]) for T in [A, B]]
            test = {j for j in range(u) if x[j] > y[j]}
            lhs = sum(q[i] * (mass(P[i], test) - mass(w, test)) for i in A)
            assert lhs == a * (1 - a) * (mass(x, test) - mass(y, test))
            limit = rng.choice([1, 2, 4, 64])
            g, h, k = [[min(limit, u * p) for p in D] for D in [x, y, w]]
            t = [a * r + (1 - a) * s for r, s in zip(g, h)]
            loss = sum(abs(r - s) for r, s in zip(t, k))
            clips += int(loss > 0)
            assert abs(sum(r * r - s * s for r, s in zip(t, k))) <= 2 * limit * loss
            assert (
                a * sum(r * r for r in g)
                + (1 - a) * sum(r * r for r in h)
                - sum(r * r for r in t)
            ) == a * (1 - a) * sum((r - s) ** 2 for r, s in zip(g, h))
            splits += 1
    assert clips > 0
    # Force iterative deletion. The second small index loses a contact
    # only once the first small index has been removed.
    q = [Q(1, 100), Q(1, 100), Q(98, 100)]
    P1 = [[1, 0, 0], [0, 1, 0], [0, 1, 0]]
    P2 = [[0, 0, 1], [0, 0, 1], [1, 0, 0]]

    def prune(q, Ps, b):
        H = list(range(len(q)))
        charges = Counter()
        removed = []
        u = len(Ps[0][0])
        while H:
            victim = None
            for d, P in enumerate(Ps):
                w = mix([q[i] for i in H], [P[i] for i in H])
                light = [v for v, z in enumerate(w) if z < b / u]
                for i in H:
                    if mass(P[i], light) > Q(1, 2):
                        for v in light:
                            charges[d, v] += q[i] * P[i][v]
                            assert charges[d, v] <= b / u
                        victim = i
                        break
                if victim is not None:
                    break
            if victim is None:
                break
            removed.append(victim)
            H.remove(victim)
        assert mass(q, removed) <= 2 * len(Ps) * b
        if H:
            mu = normal([q[i] for i in H])
            for P in Ps:
                w = mix(mu, [P[i] for i in H])
                assert all(
                    mass(P[i], [v for v, x in enumerate(w) if x >= b / u]) >= Q(1, 2)
                    for i in H
                )
        return removed

    assert prune(q, [P1, P2], Q(9, 200)) == [0, 1]
    for _ in range(100):
        prune(randlaw(9), [samples(9, 6) for _ in range(3)], Q(1, 12))
    print(
        "PASS ",
        splits,
        "selection splits,",
        clips,
        "with clipping loss, 101 pruning tests",
    )


def dirichlet(q, K, g):
    return (
        sum(
            q[i] * p * (g[i] - g[j]) ** 2
            for i, row in enumerate(K)
            for j, p in enumerate(row)
        )
        / 2
    )


def norm_checks():
    cuts = decays = 0
    for t in range(110):
        n, u = 5, 6
        q = randlaw(n) if t % 2 else normal([1, 2, 9, 50, 180])
        P = samples(n, u, positive=t % 3 == 0)
        if t % 4 == 0:
            P = [P[0]] * n
        K = switch(q, P)
        X = range(n)
        alpha = Q(1, 4)
        ok = True
        for A in subsets(n):
            a = mass(q, A)
            if not 0 < a <= alpha:
                continue
            cuts += 1
            stay = sum(q[i] * mass(K[i], A) for i in A)
            if a - stay < a / 8:
                ok = False
            b = Q(1, 4)
            w = mix(q, P)
            B = [
                v
                for v in range(u)
                if w[v] >= b / u and sum(q[i] * P[i][v] for i in A) >= w[v] / 4
            ]
            light = [v for v in range(u) if w[v] < b / u]
            assert Q(len(B), u) <= 4 * a / b
            assert stay <= sum(
                q[i] * (mass(P[i], light) + mass(P[i], B) + Q(1, 4)) for i in A
            )
        for start in X:
            f = [Q(int(i == start), q[i]) for i in X]
            for _ in range(2):
                g = [max(Z, x - 1 / alpha) for x in f]
                assert mass(q, [i for i in X if g[i]]) <= alpha
                assert norm2(q, [x - y for x, y in zip(f, g)]) <= 1 / alpha
                D = dirichlet(q, K, f)
                G = dirichlet(q, K, g)
                assert D >= G
                r = [sum(x * p for x, p in zip(f, row)) for row in K]
                assert norm2(q, r) <= norm2(q, f) - D
                assert norm2(q, f) - D == sum(q[i] * f[i] * r[i] for i in X)
                if ok:
                    sweep = sum(
                        q[i] * K[i][j] * abs(g[i] ** 2 - g[j] ** 2)
                        for i, j in product(X, repeat=2)
                    )
                    assert sweep >= norm2(q, g) / 4
                    assert sweep**2 <= 8 * G * norm2(q, g)
                    assert G >= norm2(q, g) / 128
                    if norm2(q, f) >= 4 / alpha:
                        decays += 1
                        assert norm2(q, r) <= Q(511, 512) * norm2(q, f)
                f = r
    assert cuts and decays
    print("PASS ", cuts, "small-set cuts and", decays, "nonvacuous contraction checks")


def windows_and_couplings():
    tested = 0
    nonreversible = 0
    for _ in range(36):
        n = 4
        q = randlaw(n)
        X = range(n)
        windows = []
        for d in range(4):
            # Heterogeneous factors, deliberately not commuting.
            A, B, C, D = [switch(q, samples(n, 5, positive=True)) for k in range(4)]
            P = samples(n, 5)
            L = mul(A, B)
            R = mul(C, D)
            Rback = mul(D, C)
            K = mul(mul(L, switch(q, P)), R)
            assert all(
                Rback[j][i] * q[j] == R[i][j] * q[i] for i, j in product(X, repeat=2)
            )
            nonreversible += int(
                any(q[i] * K[i][j] != q[j] * K[j][i] for i, j in product(X, repeat=2))
            )
            for i, j in product(X, repeat=2):
                x, y = mix(L[i], P), mix(Rback[j], P)
                w = mix(q, P)
                rho = sum(a * b / c for a, b, c in zip(x, y, w) if c)
                assert (
                    K[i][j] / q[j] == rho >= sum(min(a, b) for a, b in zip(x, y)) ** 2
                )
                assert rho >= Q(3, 4)
                tested += 1
            windows.append(K)
        pairs = []
        for K, L in [windows[:2], windows[2:]]:
            c = {
                (i, j, ell): q[i]
                * q[j]
                * q[ell]
                * (K[i][j] / q[j] + L[j][ell] / q[ell] - 1)
                for i, j, ell in product(X, repeat=3)
            }
            assert min(c.values()) >= 0
            for i, j in product(X, repeat=2):
                assert sum(c[i, j, ell] for ell in X) == q[i] * K[i][j]
                assert sum(c[ell, i, j] for ell in X) == q[i] * L[i][j]
                assert sum(c[i, ell, j] for ell in X) == q[i] * q[j]
            pairs.append(c)
        loads = [Counter() for k in range(4)]
        for i, j, ell, k in product(X, repeat=4):
            mass4 = pairs[0][i, j, ell] * pairs[1][ell, k, i] / (q[i] * q[ell])
            for d, edge in enumerate([(i, j), (j, ell), (ell, k), (k, i)]):
                loads[d][edge] += mass4
        for d, K in enumerate(windows):
            assert all(
                loads[d][i, j] == q[i] * K[i][j] for i, j in product(X, repeat=2)
            )
    assert nonreversible > 0
    # A stochastic stationary product without the lower bound can fail.
    # K=L=identity on three uniform states gives C_012 < 0.
    assert Q(1, 27) * (0 + 0 - 1) < 0
    print(
        "PASS ",
        tested,
        "window entries,",
        nonreversible,
        "nonreversible products, 36 four-window couplings",
    )


def route_tests():
    # Each label has its own order of contacts, with extra arcs interleaved.
    # No metricity assumption is needed to test the switching identity.
    for _ in range(90):
        q = randlaw(5)
        lists = [rng.sample(range(7), rng.randrange(1, 8)) for i in q]
        P = [normal([int(v in seq) for v in range(7)]) for seq in lists]
        paths = []
        for i, seq in enumerate(lists):
            path = [("start", i)]
            for v in seq:
                if rng.randrange(2):
                    path.append(("pad", i, v))
                path.append(v)
            path.append(("end", i))
            paths.append(path)
        old, new = Counter(), Counter()

        def add(counter, path, x):
            for a, b in zip(path, path[1:]):
                counter[a, b] += x

        w = mix(q, P)
        for i, path in enumerate(paths):
            add(old, path, q[i])
            for v in lists[i]:
                for j in range(len(q)):
                    if not P[j][v]:
                        continue
                    x = q[i] * P[i][v] * q[j] * P[j][v] / w[v]
                    walk = path[: path.index(v)] + paths[j][paths[j].index(v) :]
                    assert walk[0] == path[0] and walk[-1] == paths[j][-1]
                    add(new, walk, x)
        assert old == new
    # Affine plane, order seven. Its eight parallel classes give two
    # successive contact partitions for each of four windows.
    X = list(product(range(7), repeat=2))
    N = len(X)

    def position(i, t):
        a, b = i
        return (t, (a + t * b) % 7 if t < 7 else b)

    def path(i):
        return (
            [("s", i)]
            + [position(i, t) for t in range(4)]
            + [("gap", i)]
            + [position(i, t) for t in range(4, 8)]
            + [("z", i)]
        )

    paths = {i: path(i) for i in X}
    edges = Counter()
    for i in X:
        edges.update(zip(paths[i], paths[i][1:]))
    assert len(edges) == 10 * N and set(edges.values()) == {1}
    assert all(len(set(paths[i]) & set(paths[j])) == 1 for i, j in combinations(X, 2))
    # At each pair of switches every input/output has exactly one middle
    # label. The resulting window kernel has all entries 1/49.
    for t in range(0, 8, 2):
        T = Counter((position(i, t), position(i, t + 1)) for i in X)
        assert all(
            T[position(i, t), position(j, t + 1)] == 1 for i, j in product(X, repeat=2)
        )
    flow = Counter()
    changed = 0
    # Both triples (i,j,ell) and (ell,k,i) are uniform. Units are 1/N^3.
    for i, j, ell in product(X, repeat=3):
        k = ((i[0] + j[0] + ell[0]) % 7, (i[1] + j[1] + ell[1]) % 7)
        walk = [
            ("s", i),
            position(i, 0),
            position(j, 1),
            position(j, 2),
            position(ell, 3),
            ("gap", ell),
            position(ell, 4),
            position(k, 5),
            position(k, 6),
            position(i, 7),
            ("z", i),
        ]
        assert walk[0] == paths[i][0] and walk[-1] == paths[i][-1]
        if ell != i:
            assert walk != paths[i] and ("gap", ell) not in paths[i]
        changed += int(walk != paths[i])
        flow.update(zip(walk, walk[1:]))
    assert set(flow) == set(edges) and set(flow.values()) == {N * N}
    assert changed == N**3 - 1
    print(
        "PASS  90 asynchronous arc-load tests and affine incidence control:",
        N**3,
        "walks,",
        changed,
        "changed,",
        len(flow),
        "arc loads restored",
    )


def all_sizes():
    # Negative binary exponents avoid materializing sigma or tau.
    e = 280
    S = e + (64 << (2 * e))
    T = 16 * S + 4
    C = 100 + 2 * T
    assert 300 * ((1 << 1142) + 1) >= S
    assert 7 * S - 4 >= e and 9 <= 16  # clipping and deviation
    assert 2 + 32 + T <= C - T - 2  # discarded mass
    assert C - S >= 35  # two-switch bound
    assert 3 * Q(1, 128) < Q(1, 32)
    assert 2 * (8 * Q(1, 128) + 16 * Q(1, 256)) == Q(1, 4)
    assert (2**9 * 2**8)**2 == 2**34
    for t in (Q(1, 1024), Q(1, 64), Q(1, 128), Q(1, 256)):
        k, h = 2 + t, 2 - 5 * t
        rho = t / (512 + t)
        theta = 512 * rho
        gamma = theta / k
        assert 0 < gamma < Q(1, 2) and theta == t * (1 - rho)
        assert (2 - 6 * t) / k >= Q(9, 10)
        for x in (Q(1, 3), Q(1, 2), O, Q(3, 2), Q(199, 100), Q(2)):
            D = 1 - x / 2  # exponent of n
            assert (1 - 3 * x) * t <= 0
            assert D * k - 2 == D * h + 6 * t * D - 2 == t * D - x
            assert x + (1 - gamma) * D == 1 - gamma + (1 + gamma) * x / 2
            assert gamma * D * k == t * D - rho * t * D

    # Modified weight to the 64th power at tau = 1/64.
    def power(r, u, p):
        return min(Q(r**129, u**128), Q(r**123, u**122 * p**3))

    for p in (1, 2, 4, 9, 20):
        for u in range(2, 13):
            for r in range(2, u + 1):
                w = power(r, u, p)
                assert w <= Q(u, p**3)
                assert (w * Q(u, r)**128)**2 <= Q(u * u, p)
                for v in range(2, u + 1):
                    for m in range(max(2, r + v - u), min(v, r) + 1):
                        assert power(m, v, p) * Q(v, u)**122 >= w * Q(m, r)**129

    # Tangent inequality on a rational grid for both pairs of exponents.
    for k, h in [(130, 126), (129, 123)]:
        for base in (Q(5, 6), Q(19, 20), Q(39, 40)):
            z = base**64
            assert z <= Q(1, 4)
            for j in range(161):
                y = Q(j, 128)
                x = y**64
                tangent = Q(k, 64) * base**(k - 64) * x - Q(k - 64, 64) * base**k
                assert tangent <= min(y**k, y**h)
                if x <= z / 2:
                    assert tangent <= 0

    def clip(x):
        return min(x, Q(32))

    def phi(x):
        return 2 * x * clip(x) - clip(x)**2

    grid = [Z, O, Q(13, 2), Q(31), Q(32), Q(33), Q(97)]
    for x, y in product(grid, repeat=2):
        assert phi(x) <= 64 * x
        assert phi(x) - phi(y) - 2 * clip(y) * (x - y) >= (clip(x) - clip(y))**2
        for a in (Q(1, 19), Q(1, 2), Q(18, 19)):
            gap = a * phi(x) + (1 - a) * phi(y) - phi(a * x + (1 - a) * y)
            assert gap >= a * (1 - a) * (clip(x) - clip(y))**2
    print("PASS  all-size parameters, modified weights, tangent bound and convex energy")


def two_contacts():
    # Rare labels lose half their contacts in each interval. The reversals
    # ensure that unordered pairs need not determine a unique list.
    base = [(0, 1, 2, 3), (0, 4, 5, 6), (7, 8, 2, 9)]
    lists = base + [row[::-1] for row in base]
    ordered = [xy for row in lists for xy in combinations(row, 2)]
    assert len(set(ordered)) == len(ordered)
    u = 10
    mu = normal([1, 5000, 8000, 1, 6500, 9000])
    X = range(len(mu))
    cutoff = Q(1, 256 * u)

    def contacts(offset):
        raw = [[Q(int(v in row[offset:offset + 2]), 2) for v in range(u)] for row in lists]
        load = mix(mu, raw)
        kept = [[a if b >= cutoff else Z for a, b in zip(row, load)] for row in raw]
        assert min(map(sum, kept)) == Q(1, 2)
        P = [normal(row) for row in kept]
        assert all(not a or a >= cutoff for a in mix(mu, P))
        return P

    P, Qlaw = contacts(0), contacts(2)
    for A, B in ((P, Qlaw), (Qlaw, P)):
        x, y = mix(mu, A), mix(mu, B)
        pairs = {}
        for v, w in product(range(u), repeat=2):
            if x[v] * y[w] == 0:
                continue
            terms = [mu[i] * A[i][v] * B[i][w] for i in X]
            assert sum(t > 0 for t in terms) <= 1
            pairs[v, w] = sum(terms) / (x[v] * y[w])
        cap = max(pairs.values())
        assert cap <= 2**34 * max(mu[i] * u**2 / len(lists[i])**2 for i in X)
        K = mul(switch(mu, A), switch(mu, B))
        for i in X:
            f = [K[i][j] / mu[j] for j in X]
            assert norm2(mu, f) <= max(f) <= cap
            for j in X:
                assert f[j] == sum(A[i][v] * B[j][w] * t for (v, w), t in pairs.items())
    print("PASS  ordered contacts, heavy-vertex conditioning and both traversal orders")


def failures():
    # Keep one projected preserver in the split graph and check the same
    # subgraph under every single failure, using fresh distance matrices.
    total = 0
    for n, alphabet in ((3, 3), (4, 2)):
        arcs = list(permutations(range(n), 2))
        for digits in product(range(alphabet), repeat=len(arcs)):
            edges = [(x, y, z - 1 if n == 3 else (3 * x + y) % 4)
                     for (x, y), z in zip(arcs, digits) if z]
            if n == 4 and digits[0]:
                edges.append((0, 1, 0))
            st = (0, n - 1)
            original = lex_paths(n, edges)
            if st not in original:
                continue
            path = original[st][1]
            vertices = [0] + [edges[e][1] for e in path]
            on_path = set(vertices)
            ids = [e for e in range(len(edges)) if e not in path]
            aux = [(x + n if x in on_path else x, y, w)
                   for x, y, w in (edges[e] for e in ids)]
            detours = lex_paths(2 * n, aux)
            selected = set(path)
            pairs = set()
            faults = [(e, None) for e in range(len(edges))]
            faults += [(None, v) for v in range(1, n - 1)]
            scenarios = []
            for e, v in faults:
                alive = [i for i, (x, y, _) in enumerate(edges) if i != e and v not in (x, y)]
                scenarios.append(alive)
                if e not in path and v not in on_path:
                    continue
                rem = lex_paths(n, [edges[i] for i in alive])
                if st not in rem:
                    continue
                walk = [0] + [edges[alive[i]][1] for i in rem[st][1]]
                cut = path.index(e) + 1 if e is not None else vertices.index(v)
                prefix = set(vertices[:cut])
                suffix = set(vertices[cut + int(v is not None):])
                b = next(i for i, x in enumerate(walk) if x in suffix)
                a = max(i for i in range(b) if walk[i] in prefix)
                assert not on_path.intersection(walk[a + 1:b])
                pairs.add((walk[a] + n, walk[b]))
            assert len(pairs) <= 2 * n - 3
            for pair in pairs:
                selected.update(ids[i] for i in detours[pair][1])
            inf = 1 + sum(w for _, _, w in edges)
            for alive in scenarios:
                full = distances(n, [edges[i] for i in alive], inf)
                sub = distances(n, [edges[i] for i in alive if i in selected], inf)
                assert full[0][-1] == sub[0][-1]
                total += 1
    assert total
    print("PASS ", total, "single-arc and nonterminal-vertex failure comparisons")


def exchange_cycles():
    # Use two binary representations. Enumerate all common bases directly
    # and compare them with the cheapest cycles, including ties and loops.
    def independent(cols, S):
        span = {0}
        for i in S:
            if cols[i] in span:
                return False
            span |= {x ^ cols[i] for x in span}
        return True

    total = missing = repeated = negative = 0
    for k, A, B in ((1, [1, 1, 0], [1, 1, 1]),
                    (2, [1, 2, 3, 2, 3], [1, 2, 3, 1, 3]),
                    (3, [1, 2, 4, 7, 3, 6], [1, 2, 4, 7, 6, 5]),
                    (3, [1, 2, 4, 3, 1, 2], [1, 2, 4, 1, 2, 3])):
        E = set(range(len(A)))
        bases = [set(S) for S in combinations(sorted(E), k)
                 if independent(A, S) and independent(B, S)]
        for cost in product((-1, 0, 1), repeat=len(E)):
            def value(S):
                return sum(cost[i] for i in S)

            initial = min(bases, key=value)
            edges = {(i, j): [e for e in sorted(E - initial)
                              if independent(A, initial - {i} | {e})
                              and independent(B, initial - {j} | {e})]
                     for i, j in product(initial, repeat=2)}
            for f in initial:
                trials = []
                for r in range(k):
                    for tail in permutations(sorted(initial - {f}), r):
                        cycle = (f,) + tail
                        steps = zip(cycle, cycle[1:] + (f,))
                        for labels in product(*(edges[step] for step in steps)):
                            excess = value(labels) - value(cycle)
                            assert excess >= 0
                            negative += int(any(cost[e] < cost[i] for i, e in zip(cycle, labels)))
                            trials.append((excess, labels))
                alive = [S for S in bases if f not in S]
                assert bool(alive) == bool(trials)
                if not alive:
                    missing += 1
                    continue
                best = min(map(value, alive))
                assert min(trials)[0] == best - value(initial)
                for excess, labels in trials:
                    if excess == best - value(initial):
                        repeated += int(len(set(labels)) < len(labels))
                        support = initial | set(labels)
                        assert any(S <= support and value(S) == best for S in alive)
                total += 1
    assert min(total, missing, repeated, negative) > 0
    print("PASS ", total, "feasible and", missing, "infeasible basis deletions,",
          repeated, "cheapest cycles with repeated labels")


def main():
    print(f"Python {sys.version.split()[0]} | deterministic seed {SEED}")
    parameters()
    all_sizes()
    two_contacts()
    graphs()
    failures()
    exchange_cycles()
    finite_weights()
    geometry()
    selection_and_deletion()
    norm_checks()
    windows_and_couplings()
    route_tests()
    print(
        "All finite checks passed. The asymptotic result follows from the proof in main.tex."
    )


if __name__ == "__main__":
    main()
