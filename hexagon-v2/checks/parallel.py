"""Tiny tests of the short-transform alternative from the depth note.

Compare two representations of the same experiment. The first runs the
two whole copied Fourier registers and rounds the joint measurement by a
prefix tree. The second uses overlapping windows and the probability of
each desired digit conditional on the preceding digit being correct.
Do the same for preparation, retaining rather than resetting unused qubits.
Use both ideal and perturbed unitary transforms on the words.
"""
from functools import reduce
from itertools import product
import numpy as np
from depth import round_digits


def wave(x,d):
    return np.exp(2j*np.pi*(np.arange(d)*x % d)/d)/np.sqrt(d)


def kronall(xs):
    return reduce(np.kron,xs)


def example(R,k,noise,rng):
    # k digits of log2(R) bits, k/2 short transforms per copied register
    n=R**k
    M=R*R
    f=np.stack([wave(x,M) for x in range(M)],axis=1)
    if noise:
        # Tilt both the input and output basis of every local transform.
        def tilt():
            a=rng.normal(size=(M,M))+1j*rng.normal(size=(M,M))
            _,v=np.linalg.eigh(a+a.conj().T)
            return (v*np.exp(1j*rng.uniform(-noise,noise,size=M)))@v.conj().T
        f=tilt()@f@tilt()
    assert np.max(abs(f@f.conj().T-np.eye(M)))<1e-10
    inverse=kronall([f.conj().T]*(k//2))

    # Routing of the digits of the integer estimates. The most
    # significant physical block carries the least significant label.
    decoded=np.zeros((n,n),dtype=np.int64)
    for i,j in product(range(n),repeat=2):
        ts=[((i if t%2 else j)//M**(k//2-1-t//2))%M for t in range(k)]
        decoded[i,j]=sum(d*R**t for t,d in enumerate(round_digits(R,ts)))

    probs=[]
    err=wrong=0.
    for u in range(n):
        dig=[(u//R**j)%R for j in range(k)]
        labels=[R*x+(dig[j-1] if j else 0) for j,x in enumerate(dig)]
        # First implementation uses both full Fourier registers.
        a=abs(inverse@wave(u,n))**2
        b=abs(inverse@wave((R*u)%n,n))**2
        prob=np.outer(a,b)[decoded==u].sum()
        # First preparation keeps all high qubits as quantum workspace.
        inp=kronall([f[:,v] for v in labels])
        perm=list(range(0,2*k,2))+list(range(1,2*k,2))
        tmp=inp.reshape([R]*(2*k)).transpose(perm).reshape(n,n)
        actual=np.linalg.norm(tmp@wave(u,n).conj())**2

        # Second implementation computes each local overlap separately.
        p=r=1.
        for j,y in enumerate(labels):
            frac=0 if j==0 else (u%R**(j-1))/R**(j-1)
            phase=wave(y+frac,M)
            t=abs(f.conj().T@phase)**2
            old=dig[j-1] if j else 0
            good=((np.arange(M)-old+R//2)//R)%R==dig[j]
            p*=sum(t[good])
            ideal=np.exp(2j*np.pi*(y+frac)*np.arange(R)/M)/np.sqrt(R)
            r*=np.linalg.norm(f[:,y].reshape(R,R)@ideal.conj())**2
        err=max(err,abs(p-prob),abs(r-actual))
        if k>=4:
            wrong=max(wrong,abs(np.outer(b,a)[decoded==u].sum()-p))
        probs.append((r,p))
    assert err<2e-12
    if k>=4: assert wrong>0.1
    r,p=np.array(probs).T
    # Explicitly sum over every shift to check the amplitude and cutoff.
    z=r.mean()**2*(r*p).mean()
    z_x=np.array([r.mean()**2*np.mean([r[(x+i)%n]*p[(x+i)%n]
                                      for i in range(n)]) for x in range(n)])
    assert np.max(abs(z_x-z))<2e-14
    if z>.5:
        t=z_x/(2*z)
        assert np.max(abs(3*t-4*t**3-1))<2e-14
    return n,err,wrong,z


if __name__=="__main__":
    print("Toy widths test identities. R=2 is too small for one amplification step.")
    rng=np.random.default_rng(10845)
    for R,k in [(2,4),(2,6),(4,2),(4,4),(8,2)]:
        for noise in (0,0.008):
            n,e,b,z=example(R,k,noise,rng)
            print(f"R={R} k={k} tilt={noise}: {n} labels, error {e:.2g}, "
                  f"amplitude {z:.6f}, swapped lists {b:.3g}")
