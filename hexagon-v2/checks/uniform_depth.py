"""Finite checks for the parallel schedule. Run with python3 -B."""
from itertools import product
from fractions import Fraction


def compose(f, g):
    return f[g[0]], f[g[1]]


def suffix(maps):
    """Balanced suffix products."""
    if len(maps) == 1:
        return [maps[0]]
    left, right = maps[:len(maps)//2], maps[len(maps)//2:]
    tail = suffix(right)
    return [compose(m, tail[0]) for m in suffix(left)] + tail


def inverse(words, M):
    high = [s//M for s in words[:-1]] + [words[-1]]
    low = [s % M for s in words[:-1]]
    maps = [tuple(int((hi-c) % M > lo) for c in (0, 1))
            for hi, lo in zip(high[1:], low)]
    carries = [f[0] for f in suffix(maps + [(0, 1)])]
    x = [(h-c) % M for h, c in zip(high, carries)]
    d = [(lo-b) % M for lo, b in zip(low, x[1:])]
    return tuple(x+d)


def check_overlap():
    count = 0
    for M, r in [(2, 1), (2, 7), (4, 4), (8, 3)]:
        for inputs in product(range(M), repeat=2*r-1):
            x = inputs[:r]
            d = inputs[r:]
            s = [(M*a+b+o) % (M*M) for a,b,o in zip(x,x[1:],d)] + [x[-1]]
            assert inverse(s, M) == inputs
            count += 1
    print(f"Overlap inversion passed for {count} inputs including all offset values.")


def tree_bits(length, subset):
    """Count charges at the visited internal nodes of a power-of-two tree."""
    assert length and length & (length-1) == 0
    assert subset and all(0 <= i < length for i in subset)
    return 2*sum(len({i >> j for i in subset}) for j in range(1, length.bit_length()))


def check_segments():
    total = 0
    sizes = [1]
    for D in range(1, 10):
        seen = set()
        for marks in product((False, True), repeat=D-1):
            starts = [0]+[j+1 for j,t in enumerate(marks) if t]
            ends = starts[1:]+[D]
            for a in product(*(range(v-u) for u, v in zip(starts, ends))):
                runs = tuple((n,v-u-1-n) for u,v,n in zip(starts,ends,a))
                assert runs not in seen
                seen.add(runs)
                labels = [max(i for i, t in enumerate(starts) if t <= j)
                          for j in range(D)]
                rebuilt = []
                for i, (n, b) in enumerate(runs):
                    slots = [j-starts[i] for j,t in enumerate(labels) if t == i]
                    assert slots == list(range(1+n+b))
                    rebuilt.append((sum(0 < j <= n for j in slots),sum(j > n for j in slots)))
                assert tuple(rebuilt) == runs
                h = len(starts)
                # Scaled example with 16 available slots and 4-bit entries.
                w = 4+tree_bits(16,starts)+8*h
                B = (3*1024*4//8-2)*h
                assert B-w >= 3
                assert Fraction(1,2**w)*Fraction(7,2**(B-w)) == Fraction(7,2**B)
                total += 1
        # F(D) = sum_{t=1}^D t F(D-t), from all possibilities for the first run.
        sizes.append(sum(t*sizes[-t] for t in range(1,D+1)))
        assert len(seen) == sizes[-1]
    print(f"Checked {total} run descriptions, cutoff weights and counts.")


def check_ordering():
    # Two groups split over up to three packets each. Vary all endpoint
    # integers. Sorting occupancy and tree charges must be independent of them.
    n = 0
    for j,k in [(3,3),(4,1),(4,2),(5,2),(3,2)]:
        for values in product(range(3),repeat=j+k):
            runs = [values[:j], values[j:]]
            expected = all(x<y for group in runs for x,y in zip(group,group[1:]))
            slots = [None]*8
            ok = True
            for g, group in enumerate(runs):
                for a in range(0,len(group),2):
                    packet = group[a:a+2]
                    ok &= len(packet)==1 or packet[0]<packet[1]
                    if len(group)>2:
                        slots[(3*(a//2+3*g)+1)%8]=(g,a//2,packet)
            cost = 0
            for size in (2,4,8):
                step = size//2
                while step:
                    for i in range(8):
                        u = i ^ step
                        if u <= i:
                            continue
                        def key(t):
                            return (9,0) if t is None else t[:2]
                        if (key(slots[i])>key(slots[u])) != bool(i & size):
                            slots[i],slots[u] = slots[u],slots[i]
                    cost += tree_bits(8,[i for i,t in enumerate(slots) if t])
                    step //= 2
            if not any(values):
                first_cost = cost
            assert cost == first_cost
            active = [s for s in slots if s]
            assert active == sorted(active)
            for x,y in zip(active,active[1:]):
                if x[0]==y[0]:
                    ok &= x[2][-1] < y[2][0]
            assert ok == expected
            n += 1
    print(f"Packet order and value-independent routing weights passed for {n} lists.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_overlap()
    check_segments()
    check_ordering()
