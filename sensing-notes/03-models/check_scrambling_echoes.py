"""Check the two-spin one-pass counterexample and the oscillator example (NumPy)."""

import numpy as np


def adj(matrix):
    return matrix.conj().T


def unitary_from_generator(generator):
    # generator is anti-Hermitian, and -i times it is Hermitian.
    vals, vecs = np.linalg.eigh(-1j*generator)
    return (vecs*np.exp(1j*vals)) @ adj(vecs)


def check_spins():
    eye, x, z = np.eye(2), np.array([[0,1],[1,0]]), np.diag([1,-1])
    a, b = np.kron(x,eye), np.kron(eye,x)
    p = (np.eye(4)-np.kron(z,z))/2
    angles = [0,np.pi,np.pi/2,3*np.pi/2,.37,.91]
    choi = []
    for theta in angles:
        u = np.eye(4)-p+np.exp(1j*theta)*p
        forward_a, forward_b = b@u@a, a@u@b
        assert np.allclose(forward_a,forward_b)
        bt = adj(u)@b@u
        otoc = np.trace(adj(a)@adj(bt)@a@bt)/4
        assert np.allclose(otoc,np.cos(2*theta))
        vectorized = u.flatten()
        choi.append(np.outer(vectorized,vectorized.conj()))
        state = np.array([1,1,0,0])/np.sqrt(2)
        twice = u@u@state
        assert np.allclose(np.vdot(twice,b@twice),np.cos(2*theta))
    assert np.allclose(choi[0]+choi[1],choi[2]+choi[3])
    print('Ising: identical one-use Choi averages; OTOCs +1 and -1.')


def check_horizon(cutoff=14):
    r, alpha, beta = np.arcsinh(.5), .5, .5
    annihilator = np.diag(np.sqrt(np.arange(1,cutoff)), 1)
    eye = np.eye(cutoff)
    a, b = np.kron(annihilator,eye), np.kron(eye,annihilator)
    squeeze = unitary_from_generator(r*(adj(a)@adj(b)-a@b))
    displacement_a = unitary_from_generator(alpha*(adj(a)-a))
    displacement_b = unitary_from_generator(1j*beta*(adj(b)+b))
    dressed = adj(squeeze)@displacement_a@squeeze
    commutator = adj(displacement_b)@adj(dressed)@displacement_b@dressed
    vacuum = np.eye(cutoff**2)[:,0]
    expected_phase = -2*alpha*beta*np.sinh(r)
    ground_value = np.vdot(vacuum,commutator@vacuum)
    assert abs(ground_value-np.exp(1j*expected_phase)) < 1e-6
    out = squeeze@displacement_b@vacuum
    quadrature = (a-adj(a))/(1j*np.sqrt(2))
    shifted = quadrature@out
    mean = np.vdot(out,shifted).real
    noise = np.vdot(shifted,shifted).real-mean**2
    assert abs(mean+np.sqrt(2)*beta*np.sinh(r)) < 1e-6
    assert abs(noise-np.cosh(2*r)/2) < 1e-6
    rms = np.sqrt(2*alpha**2*noise/150)
    assert abs(rms-.05) < 1e-6
    print(f'Horizon: cutoff={cutoff}, phase={np.angle(ground_value):.7f}, 150-shot RMS={rms:.8f}')


if __name__ == '__main__':
    check_spins()
    check_horizon()
