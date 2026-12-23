"""Two projections remove label-dependent success probabilities.

Construct the actual ancillary states in a small Hilbert space, with imperfect
input states, entangled workspace and different success probabilities at
different labels. Both projections are then perturbed on purpose. Check all
inputs, and verify that forgetting the workspace test gives a wrong answer.
"""
import numpy as np


def e(t):
    return np.exp(2j*np.pi*t)


def unitary_with_first_col(first):
    z = first / np.linalg.norm(first)
    eye = np.eye(len(z),dtype=complex)
    work = np.column_stack((z,eye))
    q, _ = np.linalg.qr(work)
    q[:,0] = z
    assert np.allclose(q.conj().T @ q,eye)
    return q


def trial(m,eta,seed):
    rng = np.random.default_rng(seed)
    t = np.arange(m)
    basis = e(np.outer(t,t)/m)/np.sqrt(m)
    d = 2*m  # Fourier register and one qubit of garbage
    L = 1 << (m-1).bit_length()
    chi=[]
    probs=[]
    tests=[]
    for u in t:
        row=np.kron(basis[:,u],np.eye(2)[:,0])
        scratch=np.kron(basis[:,u],np.eye(2)[:,1])
        noise=rng.standard_normal(d)+1j*rng.standard_normal(d)
        noise-=row*np.vdot(row,noise)+scratch*np.vdot(scratch,noise)
        noise/=np.linalg.norm(noise)
        desired=.66+.32*rng.random()
        state=(np.sqrt(desired)*(row+e(.1*u)*scratch)/np.sqrt(2)+np.sqrt(1-desired)*noise)
        chi.append(unitary_with_first_col(state))
        proj=np.kron(np.outer(basis[:,u],basis[:,u].conj()),np.eye(2))
        # A noncommuting contraction, perturbed by at most eta.
        unit=rng.normal(size=d)+1j*rng.normal(size=d)
        unit/=np.linalg.norm(unit)
        tests.append((1-eta)*proj+eta*np.outer(unit,unit.conj()))
        probs.append(np.vdot(state,proj @ state).real)
        assert np.isclose(probs[-1],desired)
    assert np.ptp(probs)>1e-6
    target=(m/L)*np.mean(probs)**2
    measured=np.zeros((m,m),complex)
    missing=np.zeros((m,m),complex)
    for y in t:
        psi=np.zeros((m,d),complex)
        for u in t:
            w=chi[u][:,0].reshape(m,2)
            shifted=np.roll(w,-y,axis=0).reshape(d)
            psi[u]=chi[u].conj().T @ tests[u] @ shifted/np.sqrt(L)
            assert abs(np.sqrt(L)*psi[u,0]-probs[u]*e(u*y/m))<eta+5e-14
        assert abs(basis[:,y].conj() @ psi[:,0]-np.sqrt(m/L)*np.mean(probs))<eta+1e-13
        test=np.outer(basis[:,y],basis[:,y].conj())
        pert=eta*np.eye(m)+(1-2*eta)*test
        for x in t:
            shifted=np.roll(psi,-x,axis=0)
            measured[x,y]=np.vdot(psi[:,0],pert @ shifted[:,0])
            missing[x,y]=np.vdot(psi,pert @ shifted)
    residual=np.max(np.abs(measured-target*e(np.outer(t,t)/m)))
    bad=np.max(np.abs(missing-target*e(np.outer(t,t)/m)))
    assert residual<=3*eta+5e-14
    if eta==0:
        assert bad>1e-4
    return residual,bad


if __name__=="__main__":
    for eta in (0,1e-6,1e-3):
        data=[trial(m,eta,seed) for m in (3,4,5,7,8,9,13,16) for seed in range(30)]
        print(f"Projector error bound {eta}: max deviation {max(a for a,b in data):.3g}; "
              f"without workspace check {max(b for a,b in data):.3g}")
