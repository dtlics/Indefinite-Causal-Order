"""Check bosonic heat exchange with direct Fock amplitudes and finite tests."""

from cmath import exp as cexp
from math import acos, ceil, comb, exp, factorial, isclose, lgamma, log, log1p, sqrt


def exchange(n, nb, coupling, angle):
    u, w = coupling*n*(1+nb), coupling*nb*(1+n)
    return 1/(1+u*(1-cexp(-1j*angle))+w*(1-cexp(1j*angle)))


def fock_law(n, nb, coupling, highest_total):
    t, r = sqrt(1-coupling), sqrt(coupling)
    result = {}
    for total in range(highest_total+1):
        for i in range(total+1):
            j = total-i
            incident = (n/(1+n))**i*(nb/(1+nb))**j/((1+n)*(1+nb))
            for k in range(total+1):
                amp = sum(comb(i, u)*comb(j, k-u)*t**u*r**(i-u)
                          *(-r)**(k-u)*t**(j-k+u)
                          for u in range(max(0,k-j), min(i,k)+1))
                prob = amp*amp*factorial(k)*factorial(total-k)/(factorial(i)*factorial(j))
                result[k-i] = result.get(k-i, 0) + incident*prob
    return result


def endpoint_relative_entropies(n, nb, coupling):
    new = n+coupling*(nb-n)
    pair = new*log(new/n)-(1+new)*log((1+new)/(1+n))
    complete = coupling*(nb-n)*(log1p(1/n)-log1p(1/nb))
    return pair, complete


def binomial_tail(n, k, p):
    return sum(exp(lgamma(n+1)-lgamma(i+1)-lgamma(n-i+1)+i*log(p)+(n-i)*log1p(-p))
               for i in range(k,n+1))


if __name__ == "__main__":
    for n, nb, coupling in ((.5,.6,.04),(.4,.4,.33),(.25,.7,.75)):
        law = fock_law(n, nb, coupling, 30)
        omitted = 1-sum(law.values())
        assert -1e-11 <= omitted <= 1e-9
        for phase in (0, .37, 1.5707963267948966, 3.141592653589793):
            measured = sum(p*cexp(1j*k*phase) for k, p in law.items())
            assert abs(measured-exchange(n,nb,coupling,phase)) <= max(0,omitted)+1e-12
        reciprocal = 1/exchange(n,nb,coupling,1.5707963267948966)
        A, d = reciprocal.real-1, -reciprocal.imag
        inferred = (A-(2*n+1)*d)/(2*n*(n+1))
        assert isclose(inferred,coupling,abs_tol=1e-12)
        assert isclose(n+d/inferred,nb,abs_tol=1e-12)
        # A tag of the initial parity can estimate coupling with no change of marginals.
        priors, first = [0.0,0.0], [0.0,0.0]
        for i in range(70):
            for j in range(70):
                weight = (n/(1+n))**(i+j)/(1+n)**2
                parity = (i+j)%2
                priors[parity] += weight
                first[parity] += weight*((1-coupling)*i+coupling*nb-j)
        G = 2*n+1
        assert abs(first[1]/priors[1]-first[0]/priors[0]+coupling*G/(1+G*G)) < 1e-12
    n, nb, coupling = .5, .6, .04
    pair, complete = endpoint_relative_entropies(n,nb,coupling)
    d = .8*log(.8/.05)+.2*log(.2/.95)
    assert ceil(d/pair) == 179364 and ceil(d/complete) == 4047
    q0, q1 = [.8*(1-.9*exchange(n,nb,lam,3.141592653589793).real)/2
              for lam in (0,coupling)]
    false, hit = binomial_tail(220,15,q0), binomial_tail(220,15,q1)
    assert false < .03234 and hit > .82114
    vacuum = ceil(-log(.2)/log1p(coupling*nb))
    assert vacuum == 68
    bypass = 1/(1+(n+nb+2*n*nb)*(1-sqrt(1-coupling)))
    assert ceil(log(.2)/log((1+bypass)/2)) == 97
    q = n/(1+n)
    theta = acos(sqrt(1-coupling))
    number_difference = [(k,(1-q)/(1+q)*q**abs(k)) for k in range(-50,51)]
    characteristic = sum(weight*cexp(1j*k*theta) for k, weight in number_difference)
    equilibrium_bypass = 1/(1+2*n*(1+n)*(1-sqrt(1-coupling)))
    assert abs(characteristic-equilibrium_bypass) < 1e-12
    assert abs(sum(k*k*weight for k,weight in number_difference)-2*n*(1+n)) < 1e-12
    H = sqrt(.80*.05)+sqrt(.20*.95)
    untagged = exp(-complete/2)
    tagged_bounds = [ceil(log(H)/log((1-f)*untagged+f*bypass)) for f in (.01,.025,.05)]
    assert tagged_bounds == [801,427,241]
    A, d_mean = coupling*(n+nb+2*n*nb), coupling*(nb-n)
    change = 1-1/sqrt(1+2*A+d_mean*d_mean)
    assert abs(change - (1-fock_law(n,nb,coupling,30)[0])) < 1e-9
    shot_probability = 1-exp(log(.2)/220)
    assert .11160 < shot_probability/(1-bypass*bypass) < .11161
    assert .11799 < shot_probability/change < .11800
    print("Direct finite Fock traces, two-quadrature inversion and initial parity tags passed.")
    print(f"Endpoint D={pair:.12g}, all-output D={complete:.12g}, "
          f"specimen bounds {ceil(d/pair)}, {ceil(d/complete)}")
    print(f"220 switched trials: false alarms {false:.9f}, detection {hit:.9f}. "
          f"Freely replaceable vacuum seed: {vacuum} trials.")
    print(f"Ordinary ideal controlled-exchange bypass: dark {(1-bypass)/2:.9f}, 97 trials.")
    print("Ordinary with full final modes and 1%, 2.5%, 5% purification:", tagged_bounds)
