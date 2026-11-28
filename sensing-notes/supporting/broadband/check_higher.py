"""Check the exact parity-law identity and finite bispectral decision."""
from fractions import Fraction as F
from itertools import product
from math import prod

import numpy as np


def signs(order):
    return product((-1,1), repeat=order)


def moment_check():
    for order in range(2, 8):
        beta = F(3, 4)
        mass = [(s, (1+beta*prod(s)) / 2**order) for s in signs(order)]
        for mask in range(1 << order):
            average = sum(p * prod(s[j] for j in range(order) if mask & 1<<j) for s,p in mass)
            target = 1 if mask == 0 else beta if mask+1 == 1<<order else 0
            assert average == target


def composition_check():
    # Noncommuting classical memory channels check the order of compositions.
    rng = np.random.default_rng(4821)
    order, dim, beta = 5, 4, .7
    k = rng.uniform(size=(order,2,dim,dim))
    k /= k.sum(axis=2, keepdims=True)
    base, difference = (k[:,1]+k[:,0])/2, (k[:,1]-k[:,0])/2
    def compose(maps):
        result = np.eye(dim)
        for channel in maps:
            result = channel @ result
        return result
    avg = sum((1+beta*prod(s)) / 2**order * compose([k[j,(s[j]+1)//2] for j in range(order)]) for s in signs(order))
    rhs = compose(base) + beta*compose(difference)
    np.testing.assert_allclose(avg, rhs, atol=1e-14)
    print("five-step noncommuting channel double expansion error", np.linalg.norm(avg-rhs))


if __name__ == "__main__":
    moment_check()
    composition_check()
    v = F(9,10)
    p = ((1+v**3)/2)**2
    d = F(64)
    z = 6/d+11/d**2+6/d**3
    q = 4/d+4*z/(1-z)
    bound = (1+q**3)/2
    print("three-sign, two-block marked success", p, float(p))
    print("ordinary six-cell success <=", float(bound))
    assert p > F(74,100) and bound < F(56,100)

