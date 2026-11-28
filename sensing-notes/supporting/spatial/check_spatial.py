"""Check the conditional Brownian generator and a four-mode sensing example."""

import numpy as np


def hermitian_basis(d):
    """Hermitian Brownian increments with covariance delta_ad delta_bc/d."""
    units = np.eye(d * d).reshape(d, d, d, d)
    for i in range(d):
        yield units[i, i] / np.sqrt(d)
        for j in range(i):
            yield (units[i, j] + units[j, i]) / np.sqrt(2 * d)
            yield 1j * (units[i, j] - units[j, i]) / np.sqrt(2 * d)


def commutator(a, b):
    return a @ b - b @ a


def check_generator(d, rng):
    z = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    basis, _ = np.linalg.qr(z)
    projectors = [np.outer(v, v.conj()) for v in basis.T]
    s = sum(np.kron(p, p) for p in projectors)
    identity = np.eye(d)
    swap = np.eye(d * d).reshape(d, d, d, d).swapaxes(0, 1).reshape(d * d, d * d)
    generators = [np.kron(h, identity) + np.kron(identity, h)
                  for h in hermitian_basis(d)]
    derivative = -sum(commutator(h, commutator(h, s)) for h in generators) / 2
    prediction = 2 * (np.eye(d * d) + swap) / d - 2 * (1 + 1 / d) * s
    error = float(np.max(np.abs(derivative - prediction)))
    assert error < 1e-12
    return error


def four_mode_example():
    r, a, alpha_upper = 0.75, 0.30, 0.16
    q = a * (1 - r)
    switch_fi = a ** 2 / (q * (1 - q))
    ordered_fi_upper = alpha_upper / (r * (1 - r))
    # A visibility V maps q to (1-V)/2 + V*q.
    visibility_threshold = np.sqrt(
        0.25 * ordered_fi_upper / (a ** 2 + ordered_fi_upper * (0.5 - q) ** 2)
    )
    assert np.isclose(switch_fi / ordered_fi_upper, 225 / 148)
    return q, switch_fi, ordered_fi_upper, visibility_threshold


if __name__ == "__main__":
    random = np.random.default_rng(34621)
    for dim in (2, 3, 4, 8):
        print(f"d={dim}  Brownian generator error={check_generator(dim, random):.2e}")
    q, switch, ordered, threshold = four_mode_example()
    print(f"d=4  r=0.75  dark={q:.6f}  switch FI={switch:.6f}  "
          f"ordered FI upper={ordered:.6f}  visibility threshold={threshold:.6f}")
