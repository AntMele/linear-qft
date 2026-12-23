"""Finite checks for the vote decoder.

The tests cover its automaton, bucket coordinates, ordinal choice of
colors, error updates and sparse reconstruction. Small random partitions
are used only to test the logic of the algorithm.
"""
from functools import reduce
from itertools import combinations, permutations, product
from operator import xor
from random import Random


COLORS = range(9)
STATES = list(permutations(COLORS,2))


def step(s,i):
    if s is None or i in s:
        return None
    return (s[1],i)


def nonzero(sequence):
    if not sequence:
        return True
    # Every state after two steps agrees if the path hasn't died.
    state=next(s for s in STATES if not set(s)&set(sequence[:2]))
    for i in sequence:
        state=step(state,i)
    return state is not None


def trees():
    rng=Random(88232)
    count=0
    for _ in range(25):
        t=rng.randint(2,7)
        paths=[]
        def build(u,path,sibling):
            if not u:
                paths.append(path)
                return
            colors=rng.sample(list(COLORS),5)
            allowed=[i for i in colors if i not in path[-2:] and i!=sibling]
            i,j=allowed[:2]
            build(u-1,path+[i],j)
            build(u-1,path+[j],i)
        build(t,[],None)
        for a,b in combinations(paths,2):
            c=next(i for i in range(t) if a[i]!=b[i])
            joined=a[c:][::-1]+b[c:]
            assert nonzero(joined) and nonzero(joined[::-1])
            count+=1
    print('Distinct leaf paths tested:',count)


def cosets():
    # Two-color products have coordinates (x,y,xy,yx) in the basis
    # of A_i, A_j, A_i A_j, A_j A_i. All degree >= 3 words vanish.
    def poly(a,b):
        z=0
        while b:
            if b&1:
                z^=a
            a<<=1
            b>>=1
        return z

    def right(X,c,f):
        x,y,a,b=X
        if c==0:
            return (x^f,y,a,b^poly(y,f))
        return (x,y^f,a^poly(x,f),b)

    def key(X,c):
        return right(X,c,X[c])

    for i,j in product(COLORS,repeat=2):
        for st in STATES:
            assert step(step(step(st,i),j),i) is None
            assert step(step(st,i),i) is None
    rng=Random(2157)
    for u in range(1,11):
        for _ in range(100):
            X=(0,)*4
            for _ in range(15):
                X=right(X,rng.randrange(2),rng.getrandbits(8*u)<<1)
            assert max(a.bit_length() for a in X)<=16*u+1
            c=rng.randrange(2)
            v=rng.getrandbits(8*u)<<1
            X1=right(X,c,v)
            assert key(X,c)==key(X1,c)
            assert right(X1,c,v)==X
            assert key(X1,1-c)!=key(X,1-c) or v==0
    print('Two-color coordinates and bucket keys: passed')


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


if __name__=="__main__":
    trees()
    cosets()
    assignments()
