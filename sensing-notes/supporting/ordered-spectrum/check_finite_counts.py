"""Exact finite photon-count certificate for a signed, single Walsh tone.

Standard library only. All asserted probability bounds use rational
arithmetic, including the upper bound on the homodyne exponential.
"""
from fractions import Fraction as F
from math import comb, factorial


def choose_moment(n, k, occupation, coherence_sq):
    """E binom(C,k) in the bright output port after counting-arm loss.

    occupation=h*tau and coherence_sq=h*c^2*a^2, where h is the
    fraction sent to photon counting. Take the x^k y^k coefficient
    of the normally ordered generating function of the output mode.
    """
    terms = []
    for j in range(max(0, 2*k-n), k+1):
        a = k-j
        ways = comb(n, j) * comb(n-j, a) * comb(n-k, a)
        terms.append(ways * (occupation/n)**j * (coherence_sq/n)**a)
    return factorial(k)*sum(terms)


def bright_miss_interval(n, threshold, occupation, coherence_sq, last):
    """Consecutive tail Bonferroni sums give rigorous lower and upper bounds."""
    tail = F(0)
    for k in range(threshold, last+1):
        moment = choose_moment(n,k,occupation,coherence_sq)
        correction = (-1)**(k-threshold) * comb(k-1,threshold-1) * moment
        tail += correction
    previous = tail-correction
    return min(1-tail,1-previous), max(1-tail,1-previous)


def exponential_upper_bound(negative_argument, degree=48):
    """For y>0 bound exp(-y) by the inverse of a partial sum for exp(y)."""
    assert negative_argument > 0
    step, total = F(1), F(1)
    for j in range(1,degree+1):
        step *= negative_argument/j
        total += step
    return 1/total


def check_bonferroni():
    for threshold in range(1,5):
        for count in range(threshold,21):
            tail = 0
            for k in range(threshold,count+1):
                tail += (-1)**(k-threshold)*comb(k-1,threshold-1)*comb(count,k)
                assert tail >= 1 if (k-threshold)%2 == 0 else tail <= 1
            assert tail == 1


if __name__ == '__main__':
    check_bonferroni()
    d = 16
    modes = n = 65_536
    beta, amplitude = F(1,2), F(1,2)
    h, retained = F(3,4), F(1,4)
    tau = beta/d**2
    c_sq = beta*(1-beta)/d**2
    g = c_sq*amplitude**2
    signal_energy = n*g
    threshold = 3
    dark = (modes-1)*(h*tau)**threshold
    lo, hi = bright_miss_interval(n,threshold,h*tau,h*g,last=70)
    assert F(52656446928,10**14) < lo <= hi < F(52656446930,10**14)
    assert hi-lo < F(1,10**16)
    sign_error = exponential_upper_bound(2*retained*signal_energy/(1+2*retained*tau))
    failure = dark+hi+sign_error
    assert failure < F(1071,1_000_000)
    print(f'dark-mode union bound            {float(dark):.14f}')
    print(f'bright miss Bonferroni interval  [{float(lo):.16f}, {float(hi):.16f}]')
    print(f'bright interval width            {float(hi-lo):.3e}')
    print(f'sign-readout error upper bound   {float(sign_error):.14f}')
    print(f'signed support success at least  {float(1-failure):.12%}')
