"""Check fixed spatial order for four Haar links using exact unitary first moments."""

from itertools import combinations, product
from math import ceil, pi, sqrt

import numpy as np


def allowed_histories():
    local = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]
    words = [(a, b, c, d) for (a, c), (b, d) in product(local, repeat=2)
             if not (c and b)]  # A late, B early violates fixed A-before-B.
    charge = lambda h: (h[0]-h[3], h[1]-h[2], h[2]+h[3])
    matches = {(u, w) for u, w in combinations(words, 2) if charge(u) == charge(w)}
    assert len(matches) == 2 and len(words) == 21
    for u, w in matches:
        assert set((u, w)) in [
            {(1, -1, 0, 0), (0, 0, 1, -1)},
            {(-1, 1, 0, 0), (0, 0, -1, 1)}
        ]
    return matches


def weyl_basis(d):
    omega = np.exp(2j*pi/d)
    shift = np.roll(np.eye(d), 1, axis=0)
    return [np.linalg.matrix_power(shift, a) @ np.diag(omega**(b*np.arange(d)))
            for a, b in product(range(d), repeat=2)]


def random_isometry(rng, rows, columns):
    values = rng.normal(size=(rows, columns)) + 1j * rng.normal(size=(rows, columns))
    return np.linalg.qr(values)[0]


def partial_trace(matrix, d, memory_out, memory_in):
    return np.trace(matrix.reshape(d, memory_out, d, memory_in), axis1=0, axis2=2)


def close(left, right):
    assert np.max(np.abs(left-right)) < 2e-11


def twirl_checks(rng, d, weyls):
    mi, mo = 2, 3
    k = random_isometry(rng, d*mo, d*mi)
    im, om = np.eye(mi), np.eye(mo)
    target_id = np.eye(d)
    w = random_isometry(rng, d, d)
    # Four branch means conditional on W. Each local 1-design is integrated.
    early, late, inverse_early, inverse_late = [np.zeros_like(k) for _ in range(4)]
    for y in weyls:
        early += np.kron(y.conj().T, om) @ k @ np.kron(w @ y, im)
        late += np.kron(w @ y.conj().T, om) @ k @ np.kron(y, im)
        inverse_early += np.kron(y, om) @ k @ np.kron(y.conj().T @ w.conj().T, im)
        inverse_late += np.kron(y @ w.conj().T, om) @ k @ np.kron(y.conj().T, im)
    def transfer(w):
        return partial_trace(k @ np.kron(w, im), d, mo, mi)/d
    r = transfer(target_id)
    count = len(weyls)
    close(early/count, np.kron(target_id, transfer(w)))
    close(late/count, np.kron(w, r))
    close(inverse_early/count, np.kron(w.conj().T, r))
    close(inverse_late/count, np.kron(target_id, transfer(w.conj().T)))
    second = sum(transfer(w).conj().T @ transfer(w) for w in weyls)/count
    close(second, im/d**2)


def protocol_check(rng, d, weyls):
    # Test full states and phase, rather than only the conditional means.
    z = np.exp(0.713j)
    phi = random_isometry(rng, d, 1)[:, 0]
    w, q = random_isometry(rng, d, d), random_isometry(rng, d, d)
    swap = np.eye(d*d).reshape(d, d, d, d).transpose(1, 0, 2, 3).reshape(d*d, d*d)
    identity = np.eye(d)
    state = np.kron(phi, phi)
    overlaps = []
    for y in weyls:
        ae, be, al, bl = w@y, y, q, z*q@w.conj().T
        early = swap @ np.kron(be.conj().T, identity) @ swap @ np.kron(ae, identity) @ state
        late = np.kron(bl.conj().T @ al, identity) @ state
        overlap = np.vdot(late, early)
        close(overlap, z*abs(np.vdot(phi, y@phi))**2)
        overlaps.append(overlap)
        # If B* is supplied instead, A-forward then B* on different Bell halves
        # implements the late branch exactly (up to its hidden phase).
        bell = identity.flatten() / np.sqrt(d)
        transpose_branch = np.kron(be.conj(), ae) @ bell
        ordinary_late = np.kron(identity, bl.conj().T @ al) @ bell
        close(transpose_branch, z*ordinary_late)
    close(np.mean(overlaps), z/d)


def repeated_checks(rng, d):
    # Model a Kraus stack with arbitrary memory and a positive rare-mean cost.
    dim = 3
    u = random_isometry(rng, dim, dim)
    p = u @ np.diag([0, 0.4/d**2, 1/d**2]) @ u.conj().T
    def root_psd(matrix):
        eigs, vectors = np.linalg.eigh(matrix)
        return (vectors*np.sqrt(np.maximum(0,eigs))) @ vectors.conj().T
    ri = np.eye(dim)/sqrt(3)
    left = root_psd(np.eye(dim)-ri.conj().T@ri-p)
    small = root_psd(p)
    # A common output isometry mixes the two mean stacks while preserving L†S=0.
    out = random_isometry(rng, 2*dim, 2*dim)
    left = out[:, :dim] @ left
    small = out[:, dim:] @ small
    def isometry(w):
        return np.vstack([ri, left+w*small, sqrt(1-w*w)*small])
    for w, wp in [(-1,1), (-sqrt(3)/2,sqrt(3)/2), (-0.16,0.75), (0.2,0.2)]:
        affinity = w*wp+sqrt((1-w*w)*(1-wp*wp))
        overlap = isometry(w).conj().T @ isometry(wp)
        close(overlap,np.eye(dim)-(1-affinity)*p)
        for _ in range(10):
            alpha, beta = [random_isometry(rng, dim, 1)[:, 0] for _ in range(2)]
            current = np.vdot(alpha,beta).real
            following = np.vdot(alpha,overlap@beta).real
            assert following >= current -(1-affinity)*(1+current)/(2*d*d)-1e-12
    # If the positive overlap lower bound exceeds sqrt(19)/10, 95% is impossible.
    def excludes_95(numer, denom):
        return numer > 0 and 100*numer**2 > 19*denom**2
    def sharp(n, top, bottom):
        return excludes_95(2*top**n-bottom**n, bottom**n)
    assert sharp(112,1021,1024) and not sharp(113,1021,1024)
    assert sharp(84,255,256) and not sharp(85,255,256)
    assert excludes_95(512-3*96,512) and not excludes_95(512-3*97,512)
    p_mobile = (1+sqrt(3)/2)/2
    success = p_mobile**3 + 3*p_mobile**2*(1-p_mobile)
    print(f"d=16, real ±sqrt(3)/2: fixed-order >=113, three ideal mobile = {success:.9f}")


def main():
    pairs = allowed_histories()
    rng = np.random.default_rng(391443)
    for d in (2, 3, 5):
        basis = weyl_basis(d)
        twirl_checks(rng, d, basis)
        protocol_check(rng, d, basis)
        print(f"d={d}: fixed-order success={(1+1/d)/2:.8f}, packets for 95% >= {ceil(0.9*d)}")
    repeated_checks(rng,16)
    print(f"21 fixed-order histories, {len(pairs)} phase-sensitive pairs; all twirls verified")


if __name__ == "__main__":
    main()
