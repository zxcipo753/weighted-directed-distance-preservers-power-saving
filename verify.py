#!/usr/bin/env python3
"""Exact finite checks for A Power Saving for Exact Distance Preservers.

Python 3.9 or newer. All inputs are generated locally. The two general
bounds and the real-variable estimates are proved analytically in main.tex.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random


def log_bounds(n, terms=20):
    """Enclose ln(n) by the odd series for 2 atanh((n-1)/(n+1))."""
    x = F(n - 1, n + 1)
    low = 2 * sum(x ** (2 * i + 1) / (2 * i + 1) for i in range(terms))
    tail = 2 * x ** (2 * terms + 1) / ((2 * terms + 1) * (1 - x * x))
    return low, low + tail


def check_constants():
    # Exponents in the small-p bound and the ceiling in the diameter argument.
    assert 64**4 // 256 == 65536 > 64 * 17
    assert F(16**2, 8) == 32
    assert F(3, 4) * (1 + F(1, 2)) == F(9, 8)
    # Affine identities in a, checked on the constant and linear terms.
    new = (F(3, 4), F(3, 4))
    for old, gap in [((F(2, 3), 1), (F(-1, 12), F(1, 4))),
                     ((F(5, 6), F(2, 3)), (F(1, 12), F(-1, 12)))]:
        assert tuple(x - y for x, y in zip(old, new)) == gap

    # Use binary exponents, including where constants are exceptionally small.
    d_exp, s_exp, log_d_min = 65530, 24000, 200000
    delta = F(1, 1 << d_exp)
    gamma = F(1, 1 << 65536)
    lam = delta / 32
    assert lam == 2 * gamma
    assert lam / 2 == gamma and lam < F(1, 8)
    assert 1 - lam + (1 + lam) / 2 == F(3, 2) - gamma
    # D = n / sqrt(p). For a in [1/2,2], verify both endpoints
    # of the affine exponent relations, including D^lam <= sqrt(p).
    for a in (F(1, 2), F(2)):
        log_d = 1 - a / 2
        assert a + (1-lam)*log_d == 1-lam + (1+lam)*a/2
        assert lam*log_d <= gamma*2 <= a/2 and a >= F(2, 3)*log_d
    assert (F(2, 3) + F(1, 2)) - F(9, 8) == F(1, 24)
    assert lam * log_d_min < 1 and 1 - lam >= F(7, 8)
    assert 2 * lam / delta == F(1, 16)
    assert -1 + F(1, 8) + 2 * lam <= F(-3, 4)
    assert F(3, 8) + 2 * lam - F(2, 3) <= F(-1, 4)
    assert 3 * log_d_min // 4 >= d_exp + 1
    assert log_d_min // 4 > s_exp and log_d_min > d_exp
    assert (1 + delta) * (1 + delta) + delta - 1 <= 5 * delta
    assert 1 - delta / 2 >= F(31, 32)
    assert 3 * F(7, 24) + F(1, 8) == 1
    assert 2 * F(1, 48) + F(1, 4) == F(7, 24)
    assert F(1, 4) - F(1, 36) == F(2, 9)

    # Entropy, split cost, and clipping, without floating-point logarithms.
    lo2, hi2 = log_bounds(2)
    _, hi5 = log_bounds(5)
    assert F(69, 100) < lo2 < hi2 < F(7, 10)
    assert hi5 < F(5, 3) and 3 * (1 + hi5) < 8
    assert (s_exp - 2) * lo2 > 16000
    assert F(9, 2)**2 * 5 * delta * (1 << (40 + s_exp)) <= F(1, 2**22)
    tv = F(7, 80)
    gain = (2 * tv - F(1, 1024)) ** 2 / 2
    assert gain > F(3, 200) > (1 + 40 * hi2) / 2000
    assert F(2, 128) + F(1, 256) == F(5, 256) < F(1, 48)
    assert 6 * (F(2, 32) + F(1, 16)) == F(3, 4)
    assert 2 * 16 + 2 * (7 + 1) == 48
    assert F(9, 4) + F(1, 8) - 2 == F(3, 8)
    assert 8 - 4 - 1 == 3 and 9 * (1 - F(1, 2)) > 1
    assert (1 + delta) * (1 - delta / 2) >= 1
    assert F(1, 2) - F(1, 32) > 0
    assert 48 + s_exp - 38 <= (1 - 2 * lam) * log_d_min
    # J <= 1 + log2(D)/32. The gaps below increase with log2(D).
    j_bound = 1 + F(log_d_min, 32)
    assert F(log_d_min, 2) - 8 - j_bound >= 1
    assert F(log_d_min, 2) >= 20 + 2 * j_bound and 2 * F(1, 32) < F(1, 2)
    for j in range(1, 1101):
        cap_exp = 38 + 32 * j
        beta_exp = 14 + 2 * j - (cap_exp - 32)
        assert 14 + 2*j - (38 + 32*(j-1)) == beta_exp
        assert beta_exp == 8 - 30 * j <= -20 - 2 * j
        assert F(3 - d_exp + cap_exp + s_exp, 2) <= -20744 + 16 * j
        assert -20744 + 16 * j <= -20 - 2 * j
        assert 9 + j + 1 - 20 - 2 * j == -10 - j
    # For the unbounded range check the intercept and the sign of the slope.
    assert F(1 + 38 + s_exp, 2) <= 12020

    def surplus(j):
        return 12020 + 16 * j + F(31, 32) * (8 - 30 * j) + 20 + 2 * j

    assert surplus(1102) < surplus(1101) < 0
    assert 16 + 2 - 30 * F(31, 32) < 0
    assert F(4397409, 6553600) == (1 - 2*(tv + F(3, 1024)))**2
    loss = F(2, 2048) + F(2, 1024)
    assert loss == F(3, 1024)
    assert 4 * (1 << 38) == 1 << 40
    overlap = 1 - 2 * (tv + loss)
    assert overlap > 0 and overlap**2 - F(2, 3) == F(85027, 19660800)
    # A stationary two-state example below the threshold in the cyclic coupling.
    assert 3 * (F(1, 4) / F(1, 2)) - 2 == F(-1, 2)
    print("Constants OK. Squared overlap =", overlap**2, "> 2/3")


def shortest(n, edges):
    """Exact scalar tie break for integer lengths followed by Dijkstra."""
    adj = [[] for _ in range(n)]
    scale = 1 << len(edges)
    for k, (u, v, w) in enumerate(edges):
        adj[u].append((v, w * scale + (1 << k)))
    dist, routes = [], []
    for source in range(n):
        d, paths = {source: 0}, {source: (source,)}
        done = set()
        while True:
            v = min((x for x in d if x not in done), key=d.get, default=None)
            if v is None:
                break
            done.add(v)
            for u, w in adj[v]:
                alt = d[v] + w
                if u not in d or alt < d[u]:
                    assert u not in done
                    d[u] = alt
                    paths[u] = paths[v] + (u,)
                elif alt == d[u]:
                    assert paths[u] == paths[v] + (u,)
        dist.append(d)
        routes.extend(p for p in paths.values() if len(p) > 1)
    return dist, routes


def owned(paths):
    used, rows = set(), []
    for path in paths:
        row = []
        for u, v in zip(path, path[1:]):
            if (u, v) not in used:
                row.append(v)
                used.add((u, v))
        if row:
            rows.append(tuple(row))
    assert sum(map(len, rows)) == len(used)
    return rows, used


def check_rows(n, rows):
    seen, by_vertex = set(), [set() for _ in range(n)]
    for i, row in enumerate(rows):
        assert len(set(row)) == len(row)
        for v in row:
            by_vertex[v].add(i)
        for pair in combinations(row, 2):
            assert pair not in seen
            seen.add(pair)
    assert sum(len(r)**2 for r in rows if len(r) >= 2) <= 4 * n**2
    return by_vertex


def check_meetings(n, rows, dist):
    by_vertex = check_rows(n, rows)
    tests = 0
    for i, j in combinations(range(len(rows)), 2):
        a, b = rows[i], rows[j]
        common = [v for v in a if v in b]
        assert common[::-1] == [v for v in b if v in a]
        third = set()
        for v in common:
            other = by_vertex[v] - {i, j}
            assert not third.intersection(other)
            third.update(other)
        if len(common) < 2:
            continue

        def rt(x, y):
            return dist[x][y] + dist[y][x]

        positions = [0]
        for x, y in zip(common, common[1:]):
            positions.append(positions[-1] + rt(x, y))
        for left, right in combinations(range(len(common)), 2):
            assert positions[right] - positions[left] == rt(common[left], common[right])

        for ar, br in [(a, b), (a[::-1], b[::-1])]:
            for left, x in enumerate(ar):
                for right, y in enumerate(br):
                    meets = [v for v in ar[left:] if v in br[right:]]
                    if len(meets) < 2 or y not in dist[x] or x not in dist[y]:
                        continue
                    diameter = rt(x, y)
                    assert 0 < rt(meets[0], meets[-1]) <= diameter
                    buckets = [[] for _ in range(4)]
                    for v in meets:
                        slot = min(3, 4 * rt(meets[0], v) // diameter)
                        buckets[slot].append(v)
                    block = max(buckets, key=len)
                    assert 4 * len(block) >= len(meets)
                    assert 4 * rt(block[0], block[-1]) <= diameter
                    tests += 1
    return tests


def check_graphs():
    total = anchors = 0
    # All simple loopless four-vertex unit digraphs. Also all three-vertex
    # digraphs with each arc absent or of weight 0, 1, or 2.
    for n, states in [(4, (None, 1)), (3, (None, 0, 1, 2))]:
        arcs = [(x, y) for x in range(n) for y in range(n) if x != y]
        for weights in product(states, repeat=len(arcs)):
            edges = [(x, y, w) for (x, y), w in zip(arcs, weights) if w is not None]
            dist, paths = shortest(n, edges)
            paths.sort(key=lambda p: (-len(p), p))
            rows, used = owned(paths)
            anchors += check_meetings(n, rows, dist)
            assert all(v in dist[u] for u, v in used)
            # Also try a smaller demand family with a different ownership order.
            check_rows(n, owned(paths[1::2][::-1])[0])
            total += 1
    assert total == 8192 and anchors == 505
    # Two opposite spine paths with private incoming spokes at every vertex.
    # The two long demands mark all spine vertices, including both endpoints.
    k, spokes = 27, 3
    edges = [(k, 0, 1), (k + 1, k - 1, 2)]
    for j in range(k - 1):
        edges.extend([(j, j+1, j % 4), (j+1, j, (j+2) % 7)])
    for i in range(k * spokes):
        edges.append((k+2+i, i // spokes, 1))
    n = k + 2 + k * spokes
    dist, paths = shortest(n, edges)
    wanted = {(k, k-1), (k+1, 0)} | {(u, v) for u, v, _ in edges if u >= k+2}
    prescribed = [p for p in paths if (p[0], p[-1]) in wanted]
    rows, used = owned(prescribed)
    assert len(used) == len(edges)
    assert rows[0] == tuple(range(k)) and rows[1] == rows[0][::-1]
    assert all(len(s) == 2+spokes for s in check_rows(n, rows)[:k])
    anchors_long = check_meetings(n, rows, dist)
    assert anchors_long == k * (k - 1)
    # A common anchor with suffix on one row and prefix on the other
    # has diameter zero but leaves multiple common records.
    mid = k // 2
    assert len(set(rows[0][mid:]) & set(rows[1][:mid+1])) > 1
    print("Graph instances:", total, "plus one spine. Anchor tests:", anchors + anchors_long)


def check_restrictions():
    """Tiny restriction problems with exponent 2-delta = 7/4 and cutoff two."""
    cases = []
    plane = [tuple((i + t) % 7 for t in (0, 1, 3)) for i in range(7)]
    cases.append((7, plane + [p[::-1] for p in plane]))
    cases.append((8, plane[:4] + [(7, 3), (4, 7), (6, 7)]))
    cases.append((8, [(0, 1, 2, 3), (3, 2, 1, 0), (1, 4, 5), (6, 4), (7, 3)]))
    tested = 0
    for n, rows in cases:
        check_rows(n, rows)
        masks = [sum(1 << v for v in a) for a in rows]

        def counts(sub):
            return [bin(r & sub).count("1") for r in masks]

        def score(sub):
            numerator = sum(r*r for r in counts(sub) if r >= 2)
            return F(numerator**4, bin(sub).count("1")**7)

        universe = max(range(1, 1 << n), key=score)
        u = bin(universe).count("1")
        lengths = counts(universe)
        z = sum(r*r for r in lengths if r >= 2)
        b = universe
        while True:
            beta = F(bin(b).count("1"), u)
            local = counts(b)
            square = sum(t*t for r, t in zip(lengths, local) if r >= 2 and t >= 2)
            assert F(square, z)**4 <= beta**7
            singleton = sum(t == 1 for r, t in zip(lengths, local) if r >= 2)
            assert F(singleton, z) <= F(1, 4)
            # Check variance via the exact complementary second-moment identity.
            means = [(F(r*r, z), F(t, r)) for r, t in zip(lengths, local) if r >= 2]
            variance = sum(q * (f-beta)**2 for q, f in means)
            assert variance == (sum(q * ((1-beta)*f*f + beta*(1-f)**2)
                                    for q, f in means) - beta*(1-beta))
            tested += 1
            if not b:
                break
            b = (b-1) & universe
    assert tested == 48
    print("Restriction tests with rescaled parameters:", tested)


def check_clipping():
    # Lower bounds for the clipped curvature inequality on nonuniform densities,
    # including zero, two-sided clipping, and mass at the tangent point.
    samples = [(1,)*12, (10, 2) + (0,)*10, (7, 5) + (0,)*10,
               (0, 12) + (0,)*10, (6, 1, 1, 1, 1, 1, 1) + (0,)*5,
               (2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0)]
    logs = {i: log_bounds(i, 35) for i in range(1, 6)}

    def phi(z, side):
        if z == 0:
            return 0
        return z * logs[min(z, 5)][side] + max(z-5, 0)

    tested = 0
    for x, y in product(samples, repeat=2):
        if x == y or any(a and not b for a, b in zip(x, y)):
            continue
        assert sum(x) == sum(y) == len(x) == len(y)
        lower = diff = 0
        for a, b in zip(x, y):
            if not b:
                continue
            slope = 1 + logs[min(b, 5)][int(a >= b)]
            lower += phi(a, 0) - phi(b, 1) - slope*(a-b)
            diff += abs(min(a, 5) - min(b, 5))
        assert 2 * len(x) * lower >= diff**2
        tested += 1
    assert tested == 16
    # Completing a retained sublaw against a capacity, with one tight atom.
    cap = [F(1, 3), F(1, 2), F(7, 6)]
    retained = [F(1, 3), F(1, 3), F(1, 4)]
    missing = 1 - sum(retained)
    full = retained[:]
    full[0] += missing
    assert full[0] > cap[0] and retained[0] / sum(retained) > cap[0]
    added = missing / (sum(cap) - sum(retained))
    complete = [a + added*(b-a) for a, b in zip(retained, cap)]
    assert sum(complete) == 1 and all(a <= b for a, b in zip(complete, cap))
    assert sum(abs(a-b) for a, b in zip(full, complete)) <= 2 * missing
    print("Clipped entropy tests:", tested, "and bounded completion OK")


def check_side_step():
    """Exhaust a small one-switch model with two different reasons for removal."""
    mu = (F(1, 8), F(1, 4), F(1, 8), F(1, 2))
    supports = [(0, 1, 2), (1, 2), (0, 2, 3), (2, 3)]
    p = [[F(int(v in row), len(row)) for v in range(4)] for row in supports]
    load = [sum(a * row[v] for a, row in zip(mu, p)) for v in range(4)]
    floor, cap = F(1, 10), F(3, 2)
    light = {v for v in range(4) if load[v] < floor}
    assert light == {0}
    count = both = 0
    for weights in product(range(5), repeat=4):
        if not 0 < sum(weights) <= 4:
            continue
        w = [F(t, 4) for t in weights]
        x = [sum(a * row[v] for a, row in zip(w, p)) for v in range(4)]
        high = {v for v in range(4) if v not in light and x[v] > cap * load[v]}
        assert len(high) * floor * cap <= 1
        filtered = [a * sum(x[v] * row[v] / load[v] for v in range(4)
                            if v not in high | light) for a, row in zip(mu, p)]
        assert all(y <= cap * a for y, a in zip(filtered, mu))
        assert sum(w) - sum(filtered) == sum(x[v] for v in high | light)
        both += int(bool(high) and x[0] > 0)
        count += 1
    assert both > 0 and count == 69
    print("Side filtering tests at rescaled thresholds:", count)


def check_three_windows():
    """A tie example. Compute every closed walk and its actual directed arc loads."""
    labels = range(16)
    mu = tuple(F(256 + i, sum(range(256, 272))) for i in labels)
    bases = [(1, 2, 4, 8), (3, 5, 7, 9), (6, 10, 11, 14)]
    assert len({v for basis in bases for v in basis}) == 12

    # In a layer with direction d, labels x and x xor d meet. Private
    # vertices between layers distinguish actual entering and leaving arcs.
    def contact(step, x, d):
        return (2*step+1 + int(step >= 4), min(x, x ^ d))

    def private(step, x):
        return (2*step + int(step > 4), x)

    def entry(step, x):
        # An unchanged arc between windows one and two exposes label j.
        return (9, x) if step == 4 else private(step, x)

    rows = []
    baseline = Counter()
    for x in labels:
        row = []
        baseline[private(4, x), entry(4, x)] += mu[x]
        for step, d in enumerate(sum((list(b) for b in bases), [])):
            v = contact(step, x, d)
            row.append(v)
            baseline[entry(step, x), v] += mu[x]
            baseline[v, private(step+1, x)] += mu[x]
        rows.append(row)
    assert all(len(set(rows[i]) & set(rows[j])) <= 1 for i, j in combinations(labels, 2))

    kernels, traces = [], []
    for t, basis in enumerate(bases):
        W, trace = {}, {}
        for start in labels:
            for switches in product((0, 1), repeat=4):
                path = [entry(4*t, start)]
                x, prob = start, F(1)
                for r, (d, switch) in enumerate(zip(basis, switches)):
                    step = 4*t + r
                    y = x ^ d if switch else x
                    prob *= mu[y] / (mu[x] + mu[x ^ d])
                    path.extend((contact(step, x, d), private(step+1, y)))
                    x = y
                # A basis gives exactly one history per entry/exit pair.
                assert (start, x) not in trace
                trace[start, x] = tuple(path)
                W[start, x] = prob
        assert len(trace) == 256
        for i in labels:
            assert sum(W[i, k] for k in labels) == 1
            assert sum(mu[k]*W[k, i] for k in labels) == mu[i]
            assert all(3 * W[i, k] > 2 * mu[k] for k in labels)
        traces.append(trace)
        kernels.append(W)

    # Check the full left-center-reversed right identity on the first window.
    def switch(x, y, d):
        if y in (x, x ^ d):
            return mu[y] / (mu[x] + mu[x ^ d])
        return F(0)

    def backward(k):
        return [sum(switch(k, z, 8)*switch(z, x, 4) for z in (k, k ^ 8))
                for x in labels]

    def observe(law):
        seen = Counter()
        for i in labels:
            seen[min(i, i ^ 2)] += law[i]
        return seen

    ref = observe(mu)
    for i, k in product(labels, repeat=2):
        x = observe([switch(i, z, 1) for z in labels])
        y = observe(backward(k))
        ratio = sum(x[v]*y[v]/ref[v] for v in ref)
        assert kernels[0][i, k] == ratio*mu[k]
        assert ratio >= sum(min(x[v], y[v]) for v in ref)**2

    marginals = [Counter() for _ in bases]
    final = Counter()
    changed = count = 0
    for i, j, k in product(labels, repeat=3):
        pairs = [(i, j), (j, k), (k, i)]
        mass = mu[i]*mu[j]*mu[k]*(sum(W[x, y]/mu[y] for W, (x, y)
                                       in zip(kernels, pairs)) - 2)
        assert mass > 0
        path = [private(0, i)]
        for marginal, trace, pair in zip(marginals, traces, pairs):
            marginal[pair] += mass
            part = trace[pair]
            if path[-1] == private(4, j):
                path.append(entry(4, j))
            assert path[-1] == part[0]
            path.extend(part[1:])
        assert path[-1] == private(12, i) and len(path) == 26
        assert path[8:10] == [private(4, j), entry(4, j)]
        if j != i:
            changed += 1
        for u, v in zip(path, path[1:]):
            assert (u, v) in baseline and u[0] + 1 == v[0]
            final[u, v] += mass
        count += 1
    for marginal, W in zip(marginals, kernels):
        assert sum(marginal.values()) == 1
        assert all(marginal[i, j] == mu[i]*W[i, j] for i, j in W)
    assert final == baseline and len(final) == 400
    assert changed == 3840 and count == 4096
    print("Endpoint-preserving walks:", count, "with", len(final), "exact arc loads and three exact marginals")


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
                        (c[0] + w, c[1] + (1 << j)),
                        path + (j,),
                    )

        walk(src, 1 << src, (0, 0), ())
    return ans


def distances(n, edges, unreachable):
    a = [[0 if i == j else unreachable for j in range(n)] for i in range(n)]
    for u, v, w in edges:
        a[u][v] = min(a[u][v], w)
    for k, i, j in product(range(n), repeat=3):
        a[i][j] = min(a[i][j], a[i][k] + a[k][j])
    return a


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


def extended_distances(n, edges):
    """Floyd-Warshall with None for unreachable and a separate -infinity flag."""
    d = [[0 if i == j else None for j in range(n)] for i in range(n)]
    for u, v, w in edges:
        if d[u][v] is None or d[u][v] > w:
            d[u][v] = w
    for k, i, j in product(range(n), repeat=3):
        if d[i][k] is not None and d[k][j] is not None:
            length = d[i][k] + d[k][j]
            if d[i][j] is None or d[i][j] > length:
                d[i][j] = length
    neg = {v for v in range(n) if d[v][v] < 0}
    return {(i, j): ("-inf" if any(d[i][v] is not None and d[v][j] is not None
                                    for v in neg) else d[i][j])
            for i, j in product(range(n), repeat=2)}


def signed_instance(n, edges, pairs):
    """Construct the signed reduction independently of the distance oracle."""
    truth = extended_distances(n, edges)
    unit = lex_paths(n, [(x, y, 1) for x, y, w in edges])
    selected, bad, witnesses = set(), set(), []
    # Enumerate possible closing arcs and one cheapest simple return path
    # per arc. Keep only one witness for each strongly connected component.
    simple = lex_paths(n, edges)
    for index, (u, v, w) in enumerate(edges):
        if u in bad or (v, u) not in simple:
            continue
        (cost, _), path = simple[v, u]
        if cost + w >= 0:
            continue
        selected.update(path + (index,))
        witnesses.append(u)
        bad.update(x for x in range(n) if (x, u) in unit and (u, x) in unit)
    assert len(selected) <= n
    assert bad == {x for x in range(n) if truth[x, x] == "-inf"}
    good = [e for e, (u, v, _) in enumerate(edges) if u not in bad and v not in bad]
    # Shortest distances from an added source with all arcs of weight zero.
    a = [0] * n
    for _ in range(n - 1):
        for e in good:
            u, v, w = edges[e]
            a[v] = min(a[v], a[u] + w)
    reweighted = [(u, v, w + a[u] - a[v]) for u, v, w in (edges[e] for e in good)]
    assert all(w >= 0 for u, v, w in reweighted)
    finite = lex_paths(n, reweighted)
    for x, y in pairs:
        z = next((z for z in witnesses if (x, z) in unit and (z, y) in unit), None)
        if z is not None:
            assert truth[x, y] == "-inf"
            selected.update(unit[x, z][1])
            selected.update(unit[z, y][1])
        elif (x, y) in finite:
            (length, _), path = finite[x, y]
            assert length - a[x] + a[y] == truth[x, y]
            selected.update(good[e] for e in path)
        else:
            assert truth[x, y] is None
    sub = extended_distances(n, [edges[e] for e in sorted(selected)])
    assert all(truth[pair] == sub[pair] for pair in pairs)
    return len(witnesses)


def check_signed():
    arcs = list(permutations(range(3), 2))
    pairs = list(product(range(3), repeat=2))
    total = negative = 0
    for pattern in product((None, -1, 0, 1), repeat=len(arcs)):
        ed = [(u, v, w) for (u, v), w in zip(arcs, pattern) if w is not None]
        negative += int(signed_instance(3, ed, pairs) > 0)
        total += 1
    assert 0 < negative < total == 4096
    # Two bad components, a negative loop, parallel arcs and a separate
    # negative edge with finite shortest distance.
    ed = [(0, 1, 0), (1, 1, -1), (1, 2, 0), (3, 4, -2), (4, 3, 1),
          (4, 2, 0), (0, 5, 0), (0, 5, -2), (5, 2, 1)]
    assert signed_instance(6, ed, [(0, 2), (3, 2), (0, 5), (5, 0), (2, 2)]) == 2
    print("Signed graphs:", total, "including", negative, "with negative cycles, plus a multigraph")


def check_multigraphs():
    """Check the original and reverse demand distances using actual arc IDs."""
    rng = Random(20261228)
    for trial in range(161):
        if trial == 0:
            n = 7
            spine = [(i, i + 1, 0) for i in range(5)]
            edges = spine + [(v, u, 0) for u, v, _ in spine] + spine + [(1, 1, 0)]
            pairs = [(0, 5), (5, 0), (1, 1), (0, 6), (5, 0)]
        else:
            n = rng.randrange(2, 9)
            edges = [(rng.randrange(n), rng.randrange(n), rng.randrange(4))
                     for _ in range(2*n + 5)]
            pairs = [(rng.randrange(n), rng.randrange(n)) for _ in range(rng.randrange(n*n+1))]
        best = lex_paths(n, edges)
        inf = 1 + sum(w for _, _, w in edges)
        dist = distances(n, edges, inf)
        used, rows = set(), []
        for (x, y), (cost, path) in best.items():
            assert cost[0] == dist[x][y]
            for i, j in combinations(range(len(path) + 1), 2):
                assert best[edges[path[i]][0], edges[path[j-1]][1]][1] == path[i:j]
        for pair in pairs:
            path = best.get(pair, (None, ()))[1]
            rows.append(tuple(edges[e][1] for e in path if e not in used))
            used.update(path)
        assert sum(map(len, rows)) == len(used)
        check_rows(n, rows)
        if trial == 0:
            assert rows == [(1, 2, 3, 4, 5), (4, 3, 2, 1, 0), (), (), ()]
        sub = distances(n, [edges[e] for e in sorted(used)], inf)
        assert all(dist[i][j] == sub[i][j] for i, j in pairs)
        used.update(e for i, j in pairs for e in best.get((j, i), (None, ()))[1])
        rt = distances(n, [edges[e] for e in sorted(used)], inf)
        assert all((dist[i][j], dist[j][i]) == (rt[i][j], rt[j][i]) for i, j in pairs)
    print("Multigraphs: 160 seeded cases and one tied spine, including reverse demands")


def check_pruning():
    """A deletion on one interval makes a contact light on the other."""
    nu = [F(a, 200) for a in (2, 2, 2, 96, 98)]
    labels, vertices = range(5), range(4)
    # The first three labels form a chain. The last two have enough
    # mass to survive. Keep nu fixed until no more deletions are possible.
    contacts = [(0, 1, 1, 2, 2), (0, 0, 2, 2, 3)]
    threshold, tolerance = F(3, 200), F(1, 2)
    budget = len(vertices)*threshold/tolerance
    alive = set(labels)
    charges, removed = Counter(), Counter()
    history = []
    while True:
        candidates = []
        for t, col in enumerate(contacts):
            for i in sorted(alive):
                load = sum(nu[j] for j in alive if col[j] == col[i])
                if load < threshold:
                    candidates.append((i, t, col[i]))
        if not candidates:
            break
        assert len(candidates) == 1
        i, t, v = candidates[0]
        history.append((i, t))
        alive.remove(i)
        charges[t, v] += nu[i]
        removed[t] += nu[i]
    assert history == [(0, 0), (1, 1), (2, 0)]
    assert max(charges.values()) <= threshold
    assert max(removed.values()) <= budget
    left = sum(nu[i] for i in alive)
    assert left == 1 - sum(removed.values()) >= 1 - 2*budget
    for col in contacts:
        for i in alive:
            assert sum(nu[j]/left for j in alive if col[j] == col[i]) >= threshold
    print("Pruning: cascading deletions and both charging bounds")


def check_contacts():
    """Keep original kernels and filter only the estimated two-step mass."""
    base = [(0, 1, 2, 3), (0, 4, 5, 6), (7, 8, 2, 9)]
    rows = base + [row[::-1] for row in base]
    u = 10
    check_rows(u, rows)
    weights = (1, 5000, 8000, 1, 6500, 9000)
    mu = [F(a, sum(weights)) for a in weights]
    labels, vertices = range(len(rows)), range(u)
    threshold = F(1, 256*u)

    def contacts(offset):
        p = [[F(int(v in row[offset:offset+2]), 2) for v in vertices] for row in rows]
        load = [sum(mu[i]*p[i][v] for i in labels) for v in vertices]
        return p, load

    def matrix(p, load, floor):
        k = [[sum(p[i][v]*mu[j]*p[j][v]/load[v] for v in vertices
                  if load[v] and load[v] >= floor) for j in labels] for i in labels]
        for i, j in product(labels, repeat=2):
            assert mu[i]*k[i][j] == mu[j]*k[j][i]
        for i in labels:
            assert sum(k[i]) == sum(p[i][v] for v in vertices if load[v] >= floor)
        return k

    def multiply(a, b):
        return [[sum(a[i][h]*b[h][j] for h in labels) for j in labels] for i in labels]

    for start in (0, 2):
        p, x = contacts(start)
        q, y = contacts(2-start)
        full = multiply(matrix(p, x, 0), matrix(q, y, 0))
        partial = multiply(matrix(p, x, threshold), matrix(q, y, threshold))
        assert all(sum(row) == 1 for row in full)
        assert min(map(sum, partial)) < 1
        ratios = {}
        for v, w in product(vertices, repeat=2):
            terms = [mu[h]*p[h][v]*q[h][w] for h in labels]
            assert sum(t > 0 for t in terms) <= 1
            if min(x[v], y[w]) >= threshold:
                ratios[v, w] = sum(terms)/(x[v]*y[w])
        assert max(ratios.values()) <= max(mu)/(4*threshold**2)
        for i, j in product(labels, repeat=2):
            ratio = sum(p[i][v]*q[j][w]*t for (v, w), t in ratios.items())
            assert 0 <= partial[i][j] == mu[j]*ratio <= full[i][j]
            assert ratio <= max(ratios.values())
    print("Two ordered contacts: both directions and unnormalized retained mass")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_constants()
    check_graphs()
    check_multigraphs()
    check_restrictions()
    check_clipping()
    check_pruning()
    check_contacts()
    check_side_step()
    check_three_windows()
    check_signed()
    failures()
    exchange_cycles()
    print("PASS (finite checks only)")


if __name__ == "__main__":
    main()
