"""Sanity checks of the comparison test and the two families of phases.

Use direct matrices for the coherent test and integer arithmetic for the
rounding, periodic shifts, and boundary calculations. Small graphs here
are synthetic. Expansion at large size is proved in the note,
not something that can be certified by the finite tests.
"""
from itertools import product
from random import Random
import numpy as np


def e(t):
    return np.exp(2j*np.pi*t)


def compare():
    err=0.
    skipped=0.
    count=0
    for s,c in [(2,[1,1,2,3,3]),(3,[1,2,4,5,7,3,1]),(4,[1,2,4,8,7,11,13,9])]:
        N=1<<s
        w=2
        l=len(c)
        r=np.array(list(product([0,1],repeat=l)))
        coeff=np.array(c)
        a=np.arange(N)
        F=e(np.outer(a,a)/N)/np.sqrt(N)
        H=(-1.)**(r@r.T)/np.sqrt(len(r))
        shifts=np.array([np.roll(np.eye(N),-z,axis=0) for z in r@coeff])
        flags=(r.sum(axis=1)<=1)
        for u in range(N):
            angle=coeff*u/N%1
            approx=np.floor((1<<w)*angle)/(1<<w)
            tmp=shifts*e(-(r@approx))[:,None,None]/np.sqrt(len(r))
            U=(H@tmp.reshape(len(r),-1)).reshape(tmp.shape)
            got=sum(np.conj(z.T)@z for z in U[flags])
            eig=[]
            for z in range(N):
                turns=coeff*z/N-approx
                q=np.sin(np.pi*turns)**2
                law=np.where(r,q,1-q).prod(axis=1)
                def dist(t):
                    return np.abs(t-np.rint(t))
                assert q.mean()>=4*dist(turns).mean()**2-1e-12
                if z==u:
                    assert q.mean()<=np.pi**2/(1<<(2*w))
                elif dist((z-u)*coeff/N).mean() > 2.**(-w):
                    assert q.mean()>=4*(dist((z-u)*coeff/N).mean()-2.**(-w))**2-1e-12
                eig.append(law[flags].sum())
            target=np.diag(eig)
            err=max(err,np.linalg.norm(F.conj().T@got@F-target,2))
            skipped=max(skipped,np.linalg.norm(F.conj().T@U[0]@F-target,2))
            count+=1
    assert err<1e-12 and skipped>0.1
    print(f"Coherent label checks: {count} matrices, maximum norm error {err:.3g}")


def periodic():
    count=0
    big=small=0
    for p in (1,2,3,4,5,6,7,8):
        M=(1<<p)-1
        for a in range(M):
            d=[min(a*2**j%M,(-a)*2**j%M) for j in range(p)]
            for j,v in enumerate(d):
                if 16*v<M:
                    assert d[(j+3)%p]==8*v
            assert 8*sum(x for x in d if 16*x<M)<=sum(d)
            if a:
                assert 4*max(d)>=M
            count+=1
        for s in (p,p+2,min(3*p,13)):
            N=1<<s
            for h in range(1,N):
                boundary=[(h<<i)%N for i in range(0,s+p,p)]
                limit=max(min(b,N-b) for b in boundary)
                if limit*8>N:
                    big+=1
                    continue
                small+=1
                nonzero=False
                for b in boundary[:-1]:
                    guess=(M*b+N//2)//N
                    nonzero|=guess%M!=0
                    for j in range(p):
                        error=((M*b-N*guess)<<j)%(M*N)
                        assert min(error,M*N-error)<=2*limit*M
                assert nonzero
    assert small and big
    print(f"Cyclic weights: {count}; small/large boundary cases: {small}/{big}")


def boundary_matrix():
    # Test the averaging and spreading on a small exhaustive grid.
    # This toy instance uses 12 rows and 2 columns. Each original entry
    # modulo 4 is detected by at least 1/4 of its line whenever nonzero.
    rng=Random(87)
    B=2
    R=4
    a=np.array(list(product(range(R),repeat=B)),dtype=np.int64)
    A=a[np.any(a!=0,axis=1)][:12]
    vals=(a[1:]@A.T)%R
    assert (np.minimum(vals,R-vals).mean(axis=1)/R>1/8).all()
    assert ((vals!=0).mean(axis=1)>=1/4).all()
    total=0
    caught=0
    for flat in product(range(R),repeat=B**2):
        x=np.array(flat).reshape((B,B))
        y=A@x@A.T%R
        if any(flat):
            assert 4*np.count_nonzero(A@x%R)>=len(A)
            assert np.count_nonzero(y)*16>=len(A)**2
        repeats=rng.randrange(1,9)
        probes=np.array([rng.randrange(2) for _ in range(repeats*y.size)])
        counts=probes.reshape((repeats,*y.shape)).sum(axis=0)
        z=A.T@counts@A
        got=np.sum(x*z)%R
        want=(np.tile(y.ravel(),repeats)@probes)%R
        assert got==want
        caught+=int(np.sum(x*z.T)%R!=want)
        total+=1
    assert caught
    print(f"Boundary matrix: {total} arrays and transposes, swapped axes detected in {caught}")


def scales():
    # Rounding to powers of two and four changes the prefactors only.
    for m in range(64,2049):
        s=1<<m
        p=1<<((3*m+7)//8)
        k=p
        j=0
        while p*k<s:
            k*=4
            j+=1
        b=1<<((k.bit_length())//2)
        assert s<=k*p<4*s
        assert p**8>=s**3 and p**8<256*s**3
        assert 4**j==k//p
        assert s*(k*p)**4<=4**(5*j*4)*2**48
        assert (k*b)**16<=s**15*2**64
        assert (128*256)//4>=4**5
    print("Row sizes, expansion and boundary costs: exponents 64 through 2048 passed")


def rotations():
    from math import gcd
    count=0
    worst=0
    for p in (4,8,16,32):
        for h in (1,2,4):
            a=p*h
            T=6
            rows=np.arange(a)
            for t in range(T):
                for v in range(t):
                    for j,k in product(range(p),repeat=2):
                        multiplicity=np.count_nonzero((j-t*rows)%p==(k-v*rows)%p)
                        assert multiplicity<=gcd(t-v,p)*h<=T*h
                        worst=max(worst,multiplicity)
                        count+=1
    rng=Random(19)
    for _ in range(200):
        p=rng.choice([8,16,32])
        a=p*rng.randrange(1,5)
        T=6
        pairs=list(product(range(a),range(p)))
        S=set(rng.sample(pairs,rng.randrange(1,len(pairs)//4)))
        limit=rng.randint(1,a-1)
        alpha=limit/a
        U=[]
        for t in range(T):
            freq=[0]*p
            for i,j in S:
                freq[(j+t*i)%p]+=1
            crowded={j for j in range(p) if freq[j]>limit}
            assert len(crowded)*limit<=len(S)
            new={(i,j) for i,j in pairs if (j+t*i)%p in crowded}
            for prev in U:
                assert len(new&prev)<=len(S)**2*T/(alpha**2*a*p)+1.e-11
            U.append(new)
        assert sum(len(S&w) for w in U)<=len(S)+sum(
            len(U[i]&U[j]) for i in range(T) for j in range(i))
    print(f"Balanced row shifts: {count} column pairs and 200 crowded sets passed")


if __name__=="__main__":
    compare()
    periodic()
    boundary_matrix()
    scales()
    rotations()
