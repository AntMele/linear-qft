"""Finite checks for the parallel version. These do not prove a depth bound."""
from itertools import product
from math import pi, prod, cos
from random import Random
from intervals import (graph, intervals, dense_code, packed_forward, packed_shift,
                       incoming, dist)


def compose(a, b):
    # First a, then b.
    return (b[a[0]], b[a[1]])


def prefix(fs):
    if len(fs) < 2:
        return fs, 0, 0
    pairs = [compose(a,b) for a,b in zip(fs[::2],fs[1::2])]
    prev, cost, depth = prefix(pairs)
    # This version permits an odd number of positions.
    ret = [fs[0]]
    for i, f in enumerate(prev):
        ret.append(f)
        if 2*i+2 < len(fs):
            ret.append(compose(f,fs[2*i+2]))
    return ret, cost+len(fs)-1, depth+2


def round_digits(R,ts):
    ab = [divmod(t+R//2,R) for t in ts]
    fs = [(0,0)]
    for j in range(1,len(ts)):
        a,b = ab[j-1][0],ab[j][1]
        fs.append(tuple(int((a-e)%R>b) for e in range(2)))
    ps, cost, depth = prefix(fs)
    assert cost <= 2*len(fs)
    assert depth <= 2*(len(fs)-1).bit_length()
    return [(a-f[0])%R for (a,b),f in zip(ab,ps)]


def check_rounding():
    rng = Random(8801)
    n = 0
    for R,k in [(2,6),(4,3),(8,2)]:
        for ts in product(range(R*R),repeat=k):
            x = 0
            answer = []
            for t in ts:
                x = ((t-x+R//2)//R)%R
                answer.append(x)
            assert round_digits(R,ts)==answer
            n += 1
    for q in (4,8,16,32):
        R = 1<<q
        for k in (3,7,10,16,101,513):
            for _ in range(32):
                u = [rng.randrange(R) for _ in range(k)]
                ts = [(R*x+(u[j-1] if j else 0)+rng.randrange(-R//8,R//8+2))%(R*R)
                      for j,x in enumerate(u)]
                assert round_digits(R,ts)==u
                n += 1
    print(f"Parallel rounding: {n} lists of words, including modular wraps")


def check_intervals():
    rng = Random(3305)
    ntested = 0
    worst = 0.
    for p,t,chunk in product((7,13,35,80),(1,2,3),(1,3,7,11)):
        n=4**t
        s=n*p-rng.randrange(p)
        M=1<<s
        u=rng.randrange(M)
        gs=[graph(n//4**j,p,rng.randint(1,3),rng) for j in range(t)]
        split,arrows=intervals(gs,p,n,chunk)
        assert all(h-l<=chunk for layer in split for c in layer
                   for l,h in zip(c,c[1:]))
        w=9
        raw=dense_code([[(1<<(p*i+j))%M for j in range(p)] for i in range(n)],
                       gs,p,M)
        for cut in range(t+1):
            # Undo the dense part, then the part using short intervals.
            from intervals import transpose_apply
            a=[[rng.randrange(2) for _ in range(p)] for _ in range(2*n)]
            first=incoming(a,gs,p)
            for j in reversed(range(cut,t)):
                back=transpose_apply(first.pop(),gs[j],p)
                first[-1]=[[i+j for i,j in zip(x,y)] for x,y in zip(first[-1],back)]
            actual=packed_shift(first,gs[:cut],split[:cut+1],arrows[:cut],p)%M
            expected=sum(c*x for ac,rc in zip(a,raw) for c,x in zip(ac,rc))%M
            assert actual==expected
            ntested+=1
        compressed=packed_forward(u,s,p,gs,split,arrows,w,12*t+24)
        err=max(dist((z*u<<w)-y*M,M<<w)/M
                for a,b in zip(raw,compressed) for z,y in zip(a,b))
        worst=max(worst,err)
        assert err<3
    print(f"Cut intervals: {ntested} reverse calculations, forward error <= {worst:.4g} last-place units")


def check_compression():
    rng=Random(5501)
    for _ in range(800):
        w=rng.randint(2,38)
        m=1<<w
        xs=[rng.randrange(m) for _ in range(rng.randint(3,180))]
        answer=sum(xs)%m
        passes=0
        length=len(xs)
        while len(xs)>2:
            new=[]
            for j in range(0,len(xs)-2,3):
                a,b,c=xs[j:j+3]
                new.extend([a^b^c,((a&b | a&c | b&c)<<1)%m])
            xs=new+xs[len(xs)//3*3:]
            passes+=1
        assert sum(xs)%m==answer
        assert passes<=2*length.bit_length()
    print("Carry-save compression: 800 trials")


def lower_bound():
    # The truncated input vectors differ from the originals by pure-state
    # trace distance sqrt(1-|overlap|^2), where overlap is a product.
    for n in range(4,110):
        m=n//2
        patterns=[]
        for x in (0,1,1<<m):
            y=(-x)%(1<<n)
            lo,hi=y%(1<<m),y>>m
            assert lo in (0,(1<<m)-1)
            assert hi in (0,(1<<(n-m))-1)
            patterns.append((bool(lo),bool(hi)))
            if x:
                a=x.bit_length()-1
                overlap=prod(cos(pi*2**(a-j)) for j in range(a+7,n+1))
                assert max(0,1-overlap**2)**0.5 < 1/6
        assert len(set(patterns))==3
    print("Three distinguishing output patterns: 106 input lengths")


if __name__=="__main__":
    check_rounding()
    check_intervals()
    check_compression()
    lower_bound()
