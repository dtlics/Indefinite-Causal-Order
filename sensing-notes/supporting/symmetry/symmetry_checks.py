"""Direct matrix checks for known-metric, spin, and reciprocal ordinary strategies."""
import numpy as np
from scipy.linalg import expm
from scipy.special import gammaln


def spin_matrices(d):
    n = np.arange(d)
    e = np.sqrt((n+1)*(d-1-n))
    jp = np.diag(e[:-1], -1)
    jm = jp.T
    jz = np.diag(n-(d-1)/2)
    metric = np.fliplr(np.eye(d)) @ np.diag((-1.)**(d-1-n))
    return [(jp+jm)/2, (jp-jm)/(2j), jz], metric, e


def protocol(d):
    n = np.arange(d)
    fourier = np.exp(-2j*np.pi*np.outer(n,n)/d)/np.sqrt(d)
    clock = np.diag(np.exp(2j*np.pi*n/d))
    ops, metric, ladder = spin_matrices(d)
    frame = expm(-1j*(.87*ops[0]-.35*ops[1]+.41*ops[2]))
    twist = lambda a: metric @ a.T @ metric.conj().T
    assert np.allclose(twist(frame), frame.conj().T)
    for shift in [d//4, d//4+.17, d//4-.21, 1.1]:
        b = (fourier*np.exp(2j*np.pi*shift*n/d))@fourier.conj().T
        a1 = frame @ clock @ frame.conj().T
        b1 = frame @ b @ frame.conj().T
        assert np.allclose(twist(b1), frame@twist(b)@frame.conj().T)
        v_ord = np.trace(a1.conj().T@b1.conj().T@a1@twist(b1))/d
        v_sw = np.trace(a1.conj().T@b1.conj().T@a1@b1)/d
        phase = np.exp(2j*np.pi*shift/d)
        assert np.allclose(v_sw,phase*(1-1/d+np.exp(-2j*np.pi*shift)/d))
        if d%2 == 0:
            assert np.allclose(v_ord,phase*(np.cos(np.pi*shift)-2j*np.sin(np.pi*shift)/d))
            assert np.allclose(abs(v_ord)**2,1-(1-4/d**2)*np.sin(np.pi*shift)**2)
        elif shift == int(shift):
            assert np.allclose(v_ord,phase*(-1)**int(shift)*(1-2*shift/d))
        # Full process-state equivalence if the second port can be transposed.
        assert np.allclose((b1.T@a1.T).T, a1@b1)
    probs = []
    for k in range(1,d//2):
        xk = np.roll(np.eye(d),k,axis=0)
        total = sum(np.linalg.norm(j@xk-xk@j,'fro')**2 for j in ops)/d
        closed = k*(d-k) + np.sum((ladder-np.roll(ladder,k))**2)/d
        assert np.allclose(total,closed)
        probs.append(closed/(d*(d-1)))
    assert np.all(np.diff(probs)>=0)
    print(f"d={d}: switch + ordered visibility, covariance, multipole invariant verified")


if __name__=="__main__":
    for dim in [4,5,8,15,24,33,64]:
        protocol(dim)
