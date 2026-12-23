"""Small independent checks for the optional circuit-generation supplement.

These comparisons verify finite identities and sign conventions only.
They do not estimate the asymptotic threshold or the gate constants.
"""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import comb, factorial
import numpy as np


def e(x):
    return np.exp(2j*np.pi*x)


def interpolate():
    # Coefficient of z**(a-1) in the jth Lagrange polynomial.
    checks = 0
    for t in range(1, 9):
        basis = []
        for j in range(1, t + 1):
            poly = [F(1)]
            for h in range(1, t + 1):
                if h == j:
                    continue
                nxt = [F(0)]*(len(poly)+1)
                for i, v in enumerate(poly):
                    nxt[i] -= v*h/(j-h)
                    nxt[i+1] += v/(j-h)
                poly = nxt
            basis.append(poly)
        for a in range(1, t+1):
            v = [poly[a-1] for poly in basis]
            for i in range(1, t+1):
                assert sum(f*j**(i-1) for j, f in enumerate(v, 1)) == int(i==a)
            for p in (4, 8, 16, 32):
                B = 2**p
                value = sum(f/(B-j) for j, f in enumerate(v, 1))
                remainder = sum(f*j**t/(B**t*(B-j)) for j, f in enumerate(v, 1))
                assert value == F(1, B**a)+remainder
                checks += 1
    print("Vandermonde cancellation and exact rational remainder:", checks, "cases")


def cubic():
    rng = np.random.default_rng(42)
    err = 0.
    # Use a rectangular success projector with more than one output.
    for n in (6, 12, 24):
        for good in (1, 3, 5):
            for _ in range(25):
                U, _ = np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))
                v = U[:good,0]
                r = np.linalg.norm(v)**2
                first = np.ones(n)
                first[0] = -1
                last = np.ones(n)
                last[:good] = -1
                got = -U @ (first*(U.conj().T @ (last*U[:,0])))
                err = max(err, np.linalg.norm(got[:good]-(3-4*r)*v))
                assert abs((1-r*(3-r)**2/4)-(1-r)**2*(4-r)/4)<1e-14
    assert err<1e-13
    print(f"Two reflections with a many-dimensional good subspace: {err:.2g}")


def probes():
    rng = np.random.default_rng(20)
    errors = []
    for m in (3, 5, 6, 8, 11, 12, 17):
        L = 1 << (m-1).bit_length()
        Fm = e(np.outer(np.arange(m), np.arange(m))/m)/np.sqrt(m)
        for y in range(m):
            # Valid compressions, intentionally allowing non-real seed error.
            A = e(np.arange(m)*y/m)*np.exp(0.01j*rng.normal(size=m))*(1-0.01*rng.random(m))
            b = e(np.outer(np.arange(m),np.arange(m))/m) @ np.conj(A)/L
            direct = sum(np.conj(A[x])*np.roll(Fm, -x, axis=0) for x in range(m))/L
            errors.append(np.linalg.norm(direct-Fm*b))
            B = b*L/(2*m)
            prob = abs((3-4*abs(B)**2)*B)**2
            assert np.argmax(prob)==y
            votes = 7
            q = sum(comb(votes,i)*prob**i*(1-prob)**(votes-i)
                    for i in range(votes//2+1, votes+1))
            independent = np.zeros(m)
            for signs in product([0,1],repeat=votes):
                if sum(signs)>votes//2:
                    independent+=np.prod([prob if i else 1-prob for i in signs],axis=0)
            proj = (Fm*independent) @ Fm.conj().T
            v = proj @ A/np.sqrt(L)
            predicted = np.sqrt(L/m)*np.conj(b)*q
            errors.append(np.linalg.norm(v-Fm@predicted))
            errors.append(abs(np.linalg.norm(v)**2-(L/m)*np.sum(abs(b*q)**2)))
            v *= np.sqrt(L/m)/2
            v *= 3-4*np.linalg.norm(v)**2
            for _ in range(4):
                v *= (3-np.linalg.norm(v)**2)/2
            assert abs(np.vdot(Fm[:,y],v))**2>1-1e-12
    assert max(errors)<2e-13
    print(f"Single-word labels, probe, majority and projected preparation: {max(errors):.2g}")


def repetition_and_quotient():
    # Keep all valid quotient values, including more than one per label.
    rng=np.random.default_rng(763)
    worst=0.
    for m in (3,4,5,6,7,8,10):
        C=np.array([[1,1],[1,2]])
        r=np.array(list(product(range(m), repeat=2)))
        code=np.hstack((r, (r @ C.T)%m))
        distance=min((row!=0).sum() for row in code[1:])
        assert distance>=2
        for _ in range(20):
            x=rng.integers(0,m,4)
            assert np.all((code@x-r@(x[:2]+C.T@x[2:]))%m==0)
        R=1<<(m.bit_length()+1)
        quot,rem=divmod(R,m)
        beta=1-rem/R
        w=1-.1*rng.random(m)
        a=np.arange(quot*m).reshape(quot,m)
        for y in range(m):
            # Zero workspace component, indexed by quotient and remainder.
            psi=w[a%m]*e((a%m)*y/m)/np.sqrt(R)
            basis=e(np.arange(m)*y/m)/np.sqrt(m)
            proj=np.outer(basis,np.conj(basis))
            for x in range(m):
                z=np.roll(psi,-x,axis=1)
                val=np.vdot(psi,z@proj.T)
                expected=beta*w.mean()**2*e(x*y/m)
                worst=max(worst,abs(val-expected))
        assert worst<1e-12
    print(f"Transposed batch sums and quotient registers, max error {worst:.3g}")


def offsets():
    errs=[]
    for q in (8,12,16):
        m=2**q
        W=int(m**(7/8))
        H=int(m**(1/4))
        v=np.zeros(m)
        v[:W]=1/np.sqrt(W)
        k=(np.arange(m)+m//2)%m-m//2
        keep=abs(k)>=W
        direct=np.sum(abs(np.fft.ifft(v, norm="ortho")[keep])**2)
        z=e(k[keep]/m)
        A=sum(z**b for b in range(H))/H
        B=sum((H-b-1)*z**b for b in range(H-1))/H**2
        assert np.max(abs(1-A-H*(1-z)*B))<1e-12
        assert np.max(abs(A))<=m/(2*H*W)+1e-12
        inv=sum(A**h for h in range(28))
        ans=4*H**2/(m*W)*np.sum(abs((1-z**W)/2*B*inv)**2)
        assert direct<=m*m/(4*W**3)
        errs.append(abs(ans-direct))
    assert max(errs)<1e-12
    print(f"Loss from discarded offset frequencies: {max(errs):.2g}")


def recenter():
    # Check the exponents and the negative-binomial list weights exactly.
    cases=0
    for l in (4,9,16):
        root=F(5,8)
        center=root-F(1,2**(10*l))
        t=2**(2*l)*(root-center)
        A=[F(1), F(1,16), -F(1,9), F(2,7)]
        a=sum(r*root**j for j,r in enumerate(A))
        coefficients=[sum(r*comb(i,j)*center**(i-j) for i,r in enumerate(A) if i>=j)
                      for j in range(len(A))]
        delta=F(0)
        for j in range(1,len(A)):
            u=-F(1,2**(l*j))*coefficients[j]/coefficients[0]
            delta+=F(1,2**(l*j))*u*t**j
            # Compare the new j-slot weight with the earlier (j+1)-slot expansion.
            old_u=-F(1,2**(l*(3*j-1)))*coefficients[j]/coefficients[0]
            old_t=2**(4*l)*(root-center)
            assert F(1,2**(l*(1+j)))*old_u*old_t**j == F(1,2**(l*j))*u*t**j
        assert a/coefficients[0]==1-delta
        for m in range(1,6):
            trunc=sum(sum(delta**h for _ in combinations_with_replacement(range(m),h))
                      for h in range(6))
            assert abs((a**(-m))-(coefficients[0]**(-m))*trunc)<F(1,2**(50*l))
            cases+=1
    print("Recentered inverse powers:",cases,"rational checks")


def slots():
    # Check the ordered-tag probability and all geometric corrections exactly.
    n=0
    for lam in range(1,9):
        R=1<<(3*lam)
        for j in range(1,min(1<<lam,64)):
            base=F(comb(R,j),R**j)
            multiplier=F(1)
            for a in range(j):
                q=F(1,1<<(2*lam))*F(a,1<<lam)
                multiplier/=1-q
            assert base*multiplier==F(1,factorial(j))
            n+=1
    for j in range(1,5):
        seqs=list(product(range(8),repeat=j))
        count=sum(all(x<y for x,y in zip(t,t[1:])) for t in seqs)
        assert count==comb(8,j)
    print(f"Taylor factorials: {n} exact fractions and 4 tag enumerations passed")


if __name__=="__main__":
    interpolate()
    cubic()
    probes()
    repetition_and_quotient()
    offsets()
    recenter()
    slots()
