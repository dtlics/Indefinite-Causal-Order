"""Check the ordinary simulation of two signed polarization pulses (NumPy only)."""
from itertools import product
from math import cos, exp, log, pi, sin, sinh, sqrt

import numpy as np

I = np.eye(2)
X = np.array([[0, 1], [1, 0]], complex)
Z = np.diag([1., -1.])
SIGNS = tuple(product((-1, 1), repeat=2))


def unitary(n, rng):
    q, _ = np.linalg.qr(rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n)))
    return q


def rotation(sign, angle, axis):
    return cos(angle)*I + 1j*sign*sin(angle)*axis


def parity_terms(states):
    return [sum((s**a)*(t**b)*states[s, t] for s, t in SIGNS)/4
            for a, b in ((0, 0), (1, 1), (1, 0), (0, 1))]


def blocks(states):
    v = parity_terms(states)
    return [(v[0], v[1]), (v[2], v[3])]


def ordinary_states(g, h, dot):
    q = dot*Z + sqrt(max(0, 1-dot**2))*X
    return {(s,t): (rotation(t,h,q)@rotation(s,g,Z)).ravel()/sqrt(2)
            for s, t in SIGNS}


def switched_states(g, h, rng):
    """Arbitrary fixed port wrappings, branch unitaries and order-target input."""
    al, ar, bl, br, m0, m1 = [unitary(2, rng) for _ in range(6)]
    psi = unitary(4, rng)[:, 0]
    states = {}
    for s,t in SIGNS:
        a = al@rotation(s,g,Z)@ar
        b = bl@rotation(t,h,X)@br
        states[s,t] = np.r_[b@m0@a@psi[:2], a@m1@b@psi[2:]]
    return states


def density(states, k):
    return sum((1+k*s*t)*np.outer(v,v.conj())/4 for (s,t),v in states.items())


def trace_distance(a,b):
    return np.abs(np.linalg.eigvalsh(a-b)).sum()/2


def fisher(states, k):
    vals, vecs = np.linalg.eigh(density(states, k))
    deriv = (density(states, 1)-density(states, -1))/2
    d = vecs.conj().T@deriv@vecs
    denom = vals[:,None]+vals[None,:]
    valid = denom > 1e-12
    return np.sum(2*np.abs(d[valid])**2/denom[valid])


def envelope(g,h,k):
    s, c = sin(2*g)*sin(2*h), abs(cos(2*g)*cos(2*h))
    if c < 1e-12:
        return s*s/(1-k*k), 0
    disc = max(0, (1-(c+s)**2)*(1-(c-s)**2))
    stationary = 2*c*s*s/(1-c*c-s*s+sqrt(disc))
    x = min(abs(k)*s,stationary)
    return (s*s-x*x)/((1-k*k)*(1-(c+x)**2)), x


def simulate_block(pair, destination):
    """Isometry on two source rays. Its extension outside their span is immaterial."""
    src = np.column_stack((pair[0]+pair[1], pair[0]-pair[1]))
    dst = np.column_stack((destination[0]+destination[1], destination[0]-destination[1]))
    assert np.allclose(np.linalg.norm(src,axis=0),np.linalg.norm(dst,axis=0))
    aa, bb = np.vdot(src[:,0],src[:,1]), np.vdot(dst[:,0],dst[:,1])
    assert abs(aa) <= abs(bb)+1e-10
    ratio = aa/bb if abs(bb)>1e-12 else 0
    env0, env1 = np.array([1,0]), np.array([ratio,sqrt(max(0,1-abs(ratio)**2))])
    final = np.column_stack((np.kron(dst[:,0],env0),np.kron(dst[:,1],env1)))
    iso = final@np.linalg.pinv(src)
    assert np.allclose(iso@src,final)
    assert np.allclose(final.conj().T@final,src.conj().T@src)

    def apply(k):
        weighted = (src*np.array([(1+k)/2,(1-k)/2]))@src.conj().T
        out = iso@weighted@iso.conj().T
        n = dst.shape[0]
        return out.reshape(n,2,n,2).trace(axis1=1,axis2=3)
    return apply


def check_one(g,h,rng):
    target = switched_states(g,h,rng)
    target_blocks = blocks(target)
    weights = sin(g)*cos(g)*sin(h)*cos(h)
    overlap = np.vdot(*target_blocks[0])
    assert abs(overlap.real + np.vdot(*target_blocks[1]).real)<1e-12
    source = ordinary_states(g,h,-overlap.real/weights)
    source_blocks = blocks(source)
    assert all(abs(np.vdot(v,w))<1e-10 for v in source_blocks[0] for w in source_blocks[1])
    maps = [simulate_block(p,q) for p,q in zip(source_blocks,target_blocks)]
    for k in (-.8, -.2, 0, .45, .8):
        assert np.allclose(maps[0](k)+maps[1](k),density(target,k))
        bound,x = envelope(g,h,k)
        assert fisher(target,k) <= bound+1e-8
        # Ordinary Bell receiver with the maximizing overlap saturates the envelope.
        dot = -x/(k*sin(2*g)*sin(2*h)) if k else 0
        optimal = ordinary_states(g,h,np.clip(dot,-1,1))
        assert abs(fisher(optimal,k)-bound)<1e-8
    distance = trace_distance(density(target,.4),density(target,-.6))
    assert distance <= .5*sin(2*g)*sin(2*h)+1e-10


if __name__ == '__main__':
    rng = np.random.default_rng(82)
    for g,h in [(4*pi/180,4*pi/180),(.29,.47),(.21,.65),(pi/4,.34)]:
        for _ in range(18):
            check_one(g,h,rng)
    g = 4*pi/180
    c,s = cos(2*g)**2,sin(2*g)**2
    print(f"Four-degree jumps: Pcorrect={(1+.5*s)/2:.9f}, F(0)={s*s/(1-c*c):.9f}")
    for k in (-.6,0,.4):
        val,_ = envelope(g,g,k)
        assert abs(val-s*s/(1-(c+abs(k)*s)**2))<1e-10
        print(f"  F({k:g}) = {val:.9f}")
    def at_most_four(n, flip):
        term = (1-flip)**n
        total = term
        for i in range(1,5):
            term *= (n-i+1)*flip/(i*(1-flip))
            total += term
        return total
    rare, frequent = (1-c-.6*s)/2, (1-c+.4*s)/2
    shots = (1+at_most_four(548,rare)-at_most_four(548,frequent))/2
    assert .9 <= shots < .90024
    print(f"Fixed chronological readout at 548 pairs: Pcorrect={shots:.9f}")
    variance = log(3)/4
    cov = variance/2
    contrast = exp(-4*variance)*sinh(4*cov)
    assert abs(contrast-1/(3*sqrt(3)))<1e-14
    # Independent Gauss-Hermite integration of the two correlated phase angles.
    q,w = np.polynomial.hermite.hermgauss(32)
    a = sqrt(2*variance)*q[:,None]
    b = sqrt(2*variance)*(.5*q[:,None]+sqrt(.75)*q[None,:])
    direct = np.sum(w[:,None]*w[None,:]*np.sin(2*a)*np.sin(2*b))/pi
    assert abs(direct-contrast)<1e-12
    print(f"Continuous Gaussian rectangular windows: Pcorrect={(1+contrast)/2:.9f}")
    print("Random switched outputs regenerated at five correlations; ordinary optima verified.")
