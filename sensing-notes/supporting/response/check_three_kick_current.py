"""Three unflagged random kicks and a chronological three-qutrit readout.

Python 3, standard library. Integer pairs denote a+b*omega, omega**2=-1-omega.
"""
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, sqrt

BASIS = tuple(product(range(3), repeat=3))
ZERO = (0, 0)
SINGLET = {key: ((-1)**sum(a > b for i,a in enumerate(key) for b in key[i+1:]),0)
           for key in permutations(range(3))}
GATES = (((-21, 70, 30), 79), ((35, 14, -10), 39))


def phase(z, power):
    a, b = z
    return ((a,b), (-b, a-b), (b-a,-a))[power % 3]


def add(z, w):
    return z[0]+w[0], z[1]+w[1]


def norm2(z):
    a, b = z
    return a*a-a*b+b*b


def cycle(key, step):
    step %= 3
    return key[step:]+key[:step]


def mix(state, coeff):
    return {key:tuple(sum(coeff[j]*state.get(cycle(key,-j),ZERO)[k] for j in range(3))
                      for k in range(2)) for key in BASIS}


def kick(state, is_x, h):
    if is_x:
        return {((i+h) % 3,j,k):z for (i,j,k),z in state.items()}
    return {key:phase(z,key[0]) for key,z in state.items()}


def law(word, h, parallel_legs=False):
    if parallel_legs:
        state = SINGLET
        for j,is_x in enumerate(word):
            state = {cycle(k,j):z for k,z in state.items()}
            state = kick(state,is_x,h)
            state = {cycle(k,-j):z for k,z in state.items()}
        denominator = 6
    else:
        state = kick(SINGLET,word[0],h)
        denominator = 6
        for g,(coeff,d) in enumerate(GATES):
            state = kick(mix(state,coeff),word[g+1],h)
            denominator *= d*d
    assert sum(map(norm2,state.values())) == denominator
    out = []
    for k in range(3):
        total = 0
        for key in BASIS:
            v = ZERO
            for j in range(3):
                v = add(v, phase(state.get(cycle(key,-j), ZERO), -j*k))
            total += norm2(v)
        out.append(F(total, 9*denominator))
    assert sum(out) == 1
    return tuple(out)


def distribution(number_x,h,parallel_legs=False):
    words = [w for w in product((False,True),repeat=3) if sum(w)==number_x]
    laws = [law(w,h,parallel_legs) for w in words]
    return tuple(sum(v[i] for v in laws)/len(words) for i in range(3))


def tv(x,y):
    return sum(abs(u-v) for u,v in zip(x,y))/2


def cyclic_mark_checks():
    # The product in the displayed (left-to-right) word acquires one Weyl
    # phase for each Z preceding an X. Left rotation removes k such phases
    # when moving Z, or adds d-k when moving X.
    def word_phase(w):
        return sum(not a and b for i,a in enumerate(w) for b in w[i+1:])
    q = F(1,5)
    for d in range(3,9):
        probs = {h:[F(0) for _ in range(d)] for h in (1,-1)}
        for w in product((0,1), repeat=d):
            k = sum(w)
            for j in range(d):
                u = w[j:]+w[:j]
                assert (word_phase(w)-word_phase(u)-j*k) % d == 0
            for h in (1,-1):
                probs[h][(h*k) % d] += q**k*(1-q)**(d-k)
        for m in range(d):
            expected = sum(comb(d,k)*q**k*(1-q)**(d-k) for k in range(d+1) if k%d==m)
            assert probs[1][m] == expected == probs[-1][-m % d]


def mark_error(n,p):
    # At p* a nonzero mark occurs with probability exactly 1/2.
    law = {0:F(1)}
    for step in range(1,n+1):
        law = {j:(law.get(j,0)+p*law.get(j-1,0)+(1-p)*law.get(j+1,0))/2
               for j in range(-step,step+1)}
    return sum(v for j,v in law.items() if j<0)+law[0]/2



def check():
    for coeff,d in GATES:
        assert sum(coeff)==d and sum(v*v for v in coeff)==d*d
        assert sum(coeff[i]*coeff[(i+1)%3] for i in range(3))==0
    forward,reverse = distribution(1,1),distribution(1,-1)
    assert forward[0]==reverse[0] and forward[1:]==tuple(reversed(reverse[1:]))
    assert distribution(2,1)==reverse and distribution(2,-1)==forward
    for n in (0,3):
        assert distribution(n,1)==distribution(n,-1)
    for n in range(4):
        assert distribution(n,1,True)==distribution(n,-1,True)
    contrast = tv(forward,reverse)
    assert F(71347,100000)<contrast<F(71349,100000)
    # At p=(1+1/sqrt(3))/2 the signed multiplicity weight is 1/(2 sqrt(3)).
    p=(1+1/sqrt(3))/2
    weight = 3*p*(1-p)*(2*p-1)
    assert abs(weight-1/(2*sqrt(3)))<1e-15
    print("Conditional one-minority cyclic outcomes, h=+1:",forward)
    print("Conditional TV:",contrast,float(contrast))
    print("Ordinary sequential success:",0.5+float(contrast)/(4*sqrt(3)))
    print("Grouped ordinary two-gate tester:",0.5+weight/(2*sqrt(3)))
    print("Cyclic switch:",0.5+weight*sqrt(3)/4)
    cyclic_mark_checks()
    lo,hi = F(78867,100000),F(78868,100000)
    assert 3*(2*lo-1)**2 < 1 < 3*(2*hi-1)**2
    assert mark_error(14,hi) > F(1,20) > mark_error(15,lo)
    print("All cyclic shifts, exact optimum:",0.5+weight/2)
    print("15 optimal fresh triples needed for 95% equal-prior success.")


if __name__ == "__main__":
    check()

