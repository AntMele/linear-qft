"""Finite checks for Appendix F. Python 3, no dependencies.

The full code has enormous block sizes. The first test uses the
actual field and degree ranges to check path separation. The second
tests the syndrome and record logic on much smaller nested partitions.
It does not assume these small partitions have a good failure exponent.
"""
from functools import reduce
from itertools import combinations
from operator import xor
from random import Random


def mul(x, y, poly=0x11B):
    high = 1 << (poly.bit_length() - 1)
    v = 0
    while y:
        if y & 1:
            v ^= x
        x <<= 1
        if x & high:
            x ^= poly
        y >>= 1
    return v


MUL = tuple(bytes(mul(i, j) for j in range(256)) for i in range(256))
A = tuple((x << 4) | mul(x, mul(x, x, 0x13), 0x13) for x in range(9))
assert len({a ^ b for a, b in combinations(A, 2)}) == 36


def rank_one(i, j):
    a, b = A[i], A[j]
    v = (1, a, a ^ b, MUL[a][a ^ b])
    return bytes(MUL[x][y] for x in v for y in v[::-1])


MATRIX = {(i, j): rank_one(i, j) for i in range(9) for j in range(9) if i != j}
ID = bytes(int(i == j) for i in range(4) for j in range(4))
ZERO = bytes(16)


def mm(x, y):
    return bytes(
        MUL[x[i]][y[j]]
        ^ MUL[x[i + 1]][y[j + 4]]
        ^ MUL[x[i + 2]][y[j + 8]]
        ^ MUL[x[i + 3]][y[j + 12]]
        for i in range(0, 16, 4)
        for j in range(4)
    )


def compose(g, step):
    # Right-multiply a polynomial matrix by I + c z^m A_ij.
    m, i, j, c = step
    a = MATRIX[i, j].translate(MUL[c])
    h = dict(g)
    for k, b in g.items():
        v = mm(b, a)
        if v != ZERO:
            row = bytes(map(xor, h.get(k + m, ZERO), v))
            if row != ZERO:
                h[k + m] = row
            else:
                h.pop(k + m)
    return h


def trees(seed=1801):
    for (i, j), a in MATRIX.items():
        for (u, v), b in MATRIX.items():
            assert (mm(a, b) == ZERO) == (i == u or (i == v and j == u))
    rng = Random(seed)
    n = 0
    for t in (2, 3, 4, 5, 6):
        max_degree = t * (t + 1)
        for _ in range(4):
            nodes = [({0: ID}, set(), [])]
            for u in range(t, 0, -1):
                nxt = []
                for g, excluded, path in nodes:
                    choices = []
                    witnesses = rng.sample(range(9), 5)
                    for i in witnesses:
                        if i in excluded:
                            continue
                        m = rng.randint(1, u)
                        j = [j for j in range(9) if j != i][(m - 1) % 8]
                        choices.append((m, i, j, rng.randint(1, 255)))
                    assert len(choices) >= 3
                    a, b = next(
                        (x, y)
                        for x, y in combinations(choices, 2)
                        if (x[1], x[2]) != (y[2], y[1])
                    )
                    for step in (a, b):
                        h = compose(g, step)
                        assert compose(h, step) == g
                        nxt.append((h, set(step[1:3]), path + [step]))
                nodes = nxt
            leaves = [tuple(sorted(g.items())) for g, _, _ in nodes]
            assert len(leaves) == len(set(leaves)) == 2**t
            for (_, _, x), (_, _, y) in combinations(nodes, 2):
                k = next(k for k in range(t) if x[k] != y[k])
                steps = x[k:][::-1] + y[k:]
                assert 0 < sum(s[0] for s in steps) <= max_degree
                head = ID
                for _, i, j, c in steps:
                    head = mm(head, MATRIX[i, j].translate(MUL[c]))
                assert head != ZERO
                n += 1
    print("Noncollision tests for distinct polynomial-matrix paths:", n)


def indexed_buckets(rng, n, rounds):
    perm = []
    for _ in range(9):
        x = list(range(n))
        rng.shuffle(x)
        perm.append(x)
    pos = [{v: i for i, v in enumerate(row)} for row in perm]
    # The low coordinates are addresses in a bucket. This is a
    # reduced nested family with zero child-to-parent base offset.
    def key(c, v, u):
        return c, pos[c][v] >> u

    def slots(c, k, u):
        return perm[c][k << u : (k + 1) << u]

    universe = set(range(n))

    def family(E):
        bad = [E]
        counts = [None]
        for u in range(1, rounds + 1):
            votes = [0] * n
            for c in range(9):
                for k in range(n >> u):
                    bucket = slots(c, k, u)
                    size = sum(v in bad[-1] for v in bucket)
                    for v in bucket:
                        votes[v] += size > int(v in bad[-1])
            bad.append({v for v in range(n) if votes[v] >= 5})
            counts.append(votes)
        return bad

    def syndrome(E, u):
        syn = {}
        for c in range(9):
            for v in E:
                k = key(c, v, u)
                parity, loc = syn.get(k, (0, 0))
                syn[k] = (parity ^ 1, loc ^ (pos[c][v] % (1 << u)))
        return syn

    def vote(syn, u):
        out = {}
        for (c, k), (odd, loc) in syn.items():
            if odd:
                v = perm[c][(k << u) + loc]
                out.setdefault(v, []).append(c)
        return {v: min(colors) for v, colors in out.items() if len(colors) >= 5}

    def merge(syn, flip, u):
        syn = dict(syn)
        for k, (b, d) in syndrome(flip, u).items():
            f, g = syn.get(k, (0, 0))
            syn[k] = (f ^ b, g ^ d)
        if u == rounds:
            return syn
        nxt = {}
        for (c, k), (odd, loc) in syn.items():
            key = (c, k >> 1)
            p, d = nxt.get(key, (0, 0))
            nxt[key] = (p ^ odd, d ^ loc ^ ((k & odd) << u))
        return nxt

    def test(E):
        bad = family(E)
        R = set(E)
        syn = syndrome(R, 1)
        flips = [None]
        history = [R]
        for u in range(1, rounds + 1):
            delta = vote(syn, u)
            flips.append(delta)
            R = R.symmetric_difference(delta)
            history.append(R)
            syn = merge(syn, delta, u)
            raw = syndrome(R, min(u + 1, rounds))
            assert {k: v for k, v in syn.items() if v != (0, 0)} == {
                k: v for k, v in raw.items() if v != (0, 0)
            }
            assert R <= bad[u]
        if bad[-1]:
            return False
        assert not R
        kept = {}
        for step in range(rounds, 0, -1):
            for source in [kept, flips[step]]:
                assert len(source) == len({key(c, v, step) for v, c in source.items()})
            pending = set(kept).symmetric_difference(flips[step])
            assert pending == history[step - 1]
            kept = {}
            for u in range(step, rounds + 1):
                proposals = {}
                for c in range(9):
                    rows = {}
                    for v in pending:
                        rows.setdefault(key(c, v, u), []).append(v)
                    for (_, k), vals in rows.items():
                        if len(vals) == 1:
                            loc = reduce(xor, (pos[c][v] % (1 << u) for v in vals), 0)
                            v = perm[c][(k << u) + loc]
                            proposals.setdefault(v, c)
                kept.update(proposals)
                pending.difference_update(proposals)
                assert pending <= bad[u]
            assert not pending
            assert len(kept) == len({key(c, v, step) for v, c in kept.items()})
        assert set(kept) == E
        return True

    return universe, test


def assignments():
    rng = Random(170359)
    n = 32
    universe, test = indexed_buckets(rng, n, 4)
    examples = success = 0
    for size in range(4):
        for E in combinations(range(n), size):
            success += test(set(E))
            examples += 1
    for _ in range(2000):
        success += test(set(rng.sample(range(n), rng.randint(1, n))))
        examples += 1
    assert 0 < success < examples
    assert not test(universe)
    print("Syndrome recursions:", examples)
    print("Reconstructions with empty terminal bad set:", success)
    print("Outside the sufficient condition:", examples - success)


def check_address_cycles():
    # Test the address change in the commuting two-color arrays for
    # nontrivial K_ij, including the incomplete final cycle.
    rng = Random(39608)
    count = 0
    for u in (1, 7, 8, 9, 15, 16, 19, 24):
        d = 8 * (u // 8)
        assert d >= u - 7

        def partner(i, m):
            return [j for j in range(9) if j != i][(m - 1) % 8]

        def extend(g, i, coords):
            for m, c in coords.items():
                if c:
                    g = compose(g, (m, i, partner(i, m), c))
            return g

        for i, j in combinations(range(9), 2):

            def partial(i, j):
                return {
                    m: rng.randrange(1, 256)
                    for m in range(1, d + 1)
                    if partner(i, m) == j
                }

            a, b = partial(i, j), partial(j, i)
            assert len(a) == len(b) == u // 8
            g = compose({0: ID}, (1, (i + 2) % 9, (i + 3) % 9, 17))
            entry = extend(extend(g, j, b), i, a)
            assert entry == extend(extend(g, i, a), j, b)
            assert extend(extend(entry, i, a), j, b) == g
            assert extend(extend(entry, j, b), i, a) == g
            # The column header uses an arbitrary local representative.
            rep = {m: rng.randrange(256) for m in range(1, u + 1)}
            header = extend(extend(g, i, a), j, rep)
            address = {m: c ^ b.get(m, 0) for m, c in rep.items()}
            assert extend(header, j, address) == entry
            count += 1
    print("Two-color array and address trials:", count)


if __name__ == "__main__":
    trees()
    assignments()
    check_address_cycles()
    print("Path and reconstruction checks passed.")
