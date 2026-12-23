"""Check coherent sign correction for independently prepared Fourier words.

For a three-bit repetition code, compare a direct state-vector calculation
with an enumeration of every sign pattern, including decoder failures. The
decoder sees only its two syndrome words. The resulting success probability
can be computed independently as a product of Bernoulli probabilities.
"""
import numpy as np


def e(a):
    return np.exp(2j * np.pi * (np.asarray(a) % 1))


def band(q, w):
    n = q.bit_length() - 1
    V = np.arange(q)
    k = np.zeros((q, q), int)
    for i in range(n):
        for j in range(max(n - w - i, 0), n - i):
            k += np.outer(V >> i & 1, V >> j & 1) << (i + j)
    return e(k / q)


def fw_step(a, bit, axis):
    i = np.arange(a.shape[axis])
    signs = 1 - 2 * ((i & bit) != 0)
    return (
        np.take(a, i & ~bit, axis=axis)
        + np.take(a, i | bit, axis=axis)
        * signs.reshape([len(i) if j == axis else 1 for j in range(a.ndim)])
    ) / np.sqrt(2)


def decode(amps, *, carry=True, reverse=True):
    q = amps.shape[0]
    u, r, s = np.ogrid[:q, :q, :q]
    cols = list(range(q.bit_length() - 1))
    for j in (cols[::-1] if reverse else cols):
        bit = 1 << j
        amps = fw_step(fw_step(amps, bit, 1), bit, 2)
        h = (u + r % bit + s % bit) >> j if carry else u >> j
        amps *= 1 - 2 * (h & (r >> j) & (s >> j) & 1)
    return amps


def check_signs():
    # The repetition lift has D=x+r+s, V=(v,-v,-v). A single error in
    # a plane has syndrome (sigma,tau), with data error sigma AND tau.
    largest = 0.
    total = 0
    for m in range(1,4):
        q = 2**m
        parity = np.array([1-2*(z.bit_count()&1) for z in range(q)])
        x,r,s = np.ogrid[:q,:q,:q]
        ideal = e(((x*3)%q)/q) / np.sqrt(q**3)
        for a,b,c in np.ndindex(q,q,q):
            sigma,tau = a^b,a^c
            signs = parity[((x+r+s)%q & a) ^ (r & b) ^ (s & c)]
            enc = ideal * signs
            out = decode(enc)
            hits = (a & b) | (a & c) | (b & c)
            pr = np.sum(abs(np.tensordot(ideal[:,0,0].conj()*q,out,axes=1))**2)
            largest = max(largest,abs(pr-(hits==0)))
            if not hits:
                assert np.max(abs(out[:,sigma,tau]-ideal[:,0,0]*q)) < 1e-12
            total += 1
    assert largest<1e-12
    print(f"Sign patterns: {total}; largest fidelity discrepancy {largest:.3g}")


def check_mass():
    worst=0.
    cases=0
    wrong=[0.,0.]
    for m in (2,3,4,5):
        q = 2**m
        x,r,s = np.ogrid[:q,:q,:q]
        for w in range(1,m+1):
            retained=band(q,w)
            for y in range(q):
                v=(-y)%q
                raw=(retained[(x+r+s)%q,y]*retained[r,v]*retained[s,v])/np.sqrt(q**3)
                fy=e(np.arange(q)*y/q)/np.sqrt(q)
                expected=1.
                for j in range(m):
                    lo=1<<max(m-w-j,0)
                    ph=np.array([y,v,v]) % lo / (1<<(m-j))
                    p=np.sin(np.pi*ph)**2
                    clean=1-p
                    expected*=np.prod(clean)+sum(p[i]*clean[i-1]*clean[i-2] for i in range(3))
                def probability(out):
                    return np.sum(abs(np.tensordot(fy.conj(),out,axes=1))**2)
                worst=max(worst,abs(probability(decode(raw))-expected))
                if w==1:
                    wrong[0]=max(wrong[0],abs(probability(decode(raw,carry=False))-expected))
                    wrong[1]=max(wrong[1],abs(probability(decode(raw,reverse=False))-expected))
                cases+=1
    assert worst<1e-12 and min(wrong)>0.01
    print(f"Coherent preparation: {cases} cases, largest discrepancy {worst:.3g}")
    print("Negative controls, no carry / reversed order: %.3g / %.3g"%tuple(wrong))


def windows():
    count=0
    worst=0.
    for q,k in [(1,4),(2,3),(3,3),(4,2),(5,2)]:
        r=2**q
        N=r**k
        for u in range(N):
            ideal=e((np.arange(N)*u % N)/N)/np.sqrt(N)
            exact=np.array([1.])
            approx=np.array([1.])
            for j in range(k):
                hi=(u//r**j)%r
                lo=(u//r**(j-1))%r if j else 0
                beta=(u%r**(j-1))/r**(j-1) if j>=2 else 0
                v=hi*r+lo
                low=e(np.arange(r)*v/(r*r))/np.sqrt(r)
                exact=np.kron(exact,e(np.arange(r)*(v+beta)/(r*r))/np.sqrt(r))
                approx=np.kron(approx,low)
            assert np.linalg.norm(ideal-approx)<=2*np.pi*k/r+1e-12
            worst=max(worst,np.linalg.norm(ideal-exact))
            count+=1
    print(f"Overlapping preparation windows: {count} labels, largest exact discrepancy {worst:.3g}")
    assert worst<1e-12


if __name__=="__main__":
    check_signs()
    check_mass()
    windows()
