"""Test the interval arithmetic in the direct Fourier-label check.

The dense encoder below uses individual angular positions. The compressed
encoder uses one integer per maximal interval. The transpose must give the
exact same modular shift even for edges that wrap across a word boundary.
These small tests use random graphs and do not assume any expansion property.
"""
from random import Random
from itertools import product


def graph(n,p,d,rng):
    # Each row of each layer is a sum of cyclic shifts. There are exactly
    # n/4 output rows with 4d summands. Edges may repeat in these tests.
    out=[[] for _ in range(n//4)]
    for _ in range(d):
        order=list(range(n))
        rng.shuffle(order)
        for t,i in enumerate(order):
            out[t//4].append((i,rng.randrange(p)))
    return out


def dense_apply(x,graph,p,mod):
    return [[sum(x[i][(t+b)%p] for i,b in row)%mod for t in range(p)]
            for row in graph]


def transpose_apply(x,graph,p):
    y=[[0]*p for _ in range(len(x)*4)]
    for row,values in zip(graph,x):
        for i,b in row:
            for t in range(p):
                y[i][(t+b)%p]+=values[t]
    return y


def dense_code(x,graphs,p,mod):
    pad=[[0]*p]
    if not graphs:
        return x+pad*len(x)
    g,*gs=graphs
    v=dense_code(dense_apply(x,g,p,mod),gs,p,mod)
    return x+v+dense_apply(v+pad*len(v),g,p,mod)+pad*len(g)


def intervals(graphs,p,n,chunk=None):
    # At (i,t) the weight is 2**(t-left) times the weight at (i,left).
    # Subdivide at every incoming change, including the wrap to index zero.
    cuts=list(range(0,p,chunk or p))+[p]
    splits=[[cuts[:] for _ in range(n)]]
    arrows=[]
    for g in graphs:
        cut=[]
        route=[]
        for row in g:
            breaks={0,p}
            for i,b in row:
                breaks.update((t-b)%p for t in splits[-1][i])
            breaks=sorted(breaks)
            cut.append(breaks)
            instructions=[]
            for l,h in zip(breaks,breaks[1:]):
                part=[]
                for i,b in row:
                    t=(l+b)%p
                    c=splits[-1][i]
                    idx=max(j for j,k in enumerate(c) if k<=t)
                    assert t+(h-l)<=c[idx+1]
                    part.append((i,idx,t-c[idx]))
                instructions.append(part)
            route.append(instructions)
        arrows.append(route)
        splits.append(cut)
    return splits,arrows


def incoming(bits,graphs,p):
    # Backpropagate the dual through the length-increasing half only.
    inp=[]
    for g in graphs:
        b=len(g)
        inp.append(bits[:4*b])
        tmp=transpose_apply(bits[6*b:7*b],g,p)
        bits=[[a+b for a,b in zip(w,v)] for w,v in zip(bits[4*b:6*b],tmp)]
    return inp+[bits[:len(bits)//2]]


def packed_shift(first,graphs,splits,arrows,p):
    carry=None
    for j in reversed(range(len(first))):
        x=first[j]
        coeff=[[sum(row[l+t]<<t for t in range(h-l))
                for l,h in zip(table,table[1:])] for row,table in zip(x,splits[j])]
        if carry is not None:
            for row,routes in zip(carry,arrows[j]):
                for a,subs in zip(row,routes):
                    for i,k,t in subs:
                        coeff[i][k]+=a<<t
        carry=coeff
    return sum(z<<(i*p+l) for i,row in enumerate(carry)
               for z,l in zip(row,splits[0][i]))


def packed_forward(u,s,p,graphs,splits,arrows,bits,extra):
    # Keep extra bits in the length-decreasing half of the encoder.
    cur=[[(u<<(p*i+h+extra))>>s & ((1<<(h-l+extra))-1)
          for l,h in zip(c,c[1:])] for i,c in enumerate(splits[0])]
    levels=[]
    for j,table in enumerate(splits):
        localbits=bits+4*j
        levels.append([[z>>(h-l+extra-t-localbits) & ((1<<localbits)-1)
                        for z,l,h in zip(row,c,c[1:]) for t in range(h-l)]
                        for row,c in zip(cur,table)])
        if j==len(graphs):
            break
        nxt=[]
        for c,route in zip(splits[j+1],arrows[j]):
            row=[]
            for l,h,inps in zip(c,c[1:],route):
                z=0
                for i,k,t in inps:
                    length=table[i][k+1]-table[i][k]
                    z+=cur[i][k]>>(length-t-(h-l))
                row.append(z & ((1<<(h-l+extra))-1))
            nxt.append(row)
        cur=nxt
    pad=[[0]*p]
    v=levels.pop()
    v+=pad*len(v)
    for j in reversed(range(len(graphs))):
        g=graphs[j]
        mod=1<<(bits+4*(j+1))
        z=dense_apply(v+pad*len(v),g,p,mod)
        v=levels[j]+[[a>>4 for a in row] for row in v+z]+pad*len(g)
    return v


def dist(a,m):
    r=a%m
    return min(r,m-r)


def trials():
    rng=Random(1700)
    count=bad=0
    worst=0
    for p,t in product((1,2,7,9,16,33,66),(1,2,3)):
        for _ in range(8):
            n=4**t
            s=n*p-rng.randrange(p)
            m=1<<s
            u=rng.randrange(m)
            graphs=[graph(n//4**j,p,rng.randint(1,3),rng) for j in range(t)]
            splits,arrows=intervals(graphs,p,n)
            bits=[[rng.randrange(2) for _ in range(p)] for _ in range(2*n)]
            actual=packed_shift(incoming(bits,graphs,p),graphs,splits,arrows,p)%m
            inputrow=[[(1<<(i*p+j))%m for j in range(p)] for i in range(n)]
            data=dense_code(inputrow,graphs,p,m)
            expect=sum(x*y for a,b in zip(bits,data) for x,y in zip(a,b))%m
            assert actual==expect
            w=9
            compressed=packed_forward(u,s,p,graphs,splits,arrows,w,12*t+24)
            err=max(dist((z*u<<w)-y*m,m<<w)/m
                    for a,b in zip(data,compressed) for z,y in zip(a,b))
            worst=max(err,worst)
            assert err<=3.0
            cnt=sum(len(c)-1 for lvl in splits for c in lvl)
            assert cnt<=sum(n//4**j*min(p,24**j) for j in range(t+1))
            if p>2:
                # The cyclic version collapses a carry to the first bit of the
                # same word instead of the next word. It generally disagrees.
                rev=incoming(bits,graphs,p)
                z=rev.pop()
                for direct,g in zip(reversed(rev),reversed(graphs)):
                    tmp=transpose_apply(z,g,p)
                    z=[[a+b for a,b in zip(v,row)] for v,row in zip(tmp,direct)]
                assert sum(a<<(i*p+j) for i,row in enumerate(z) for j,a in enumerate(row))%m==actual
                wrong=sum((sum(a<<j for j,a in enumerate(row))%((1<<p)-1))<<(i*p)
                          for i,row in enumerate(z))
                bad+=int((wrong-actual)%m!=0)
            count+=1
    print(f'{count} exact interval transpose checks; worst forward error = {worst:.4g} last-place units')
    print(f'Incorrect cyclic carries changed the shift in {bad} trials')
    assert bad>45


if __name__=="__main__":
    trials()
