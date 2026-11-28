"""Check thermal overlap, its cost with signal seeding, and a coherent storage receiver."""

import cmath
import math


def close(x, y, tol=2e-10):
    assert abs(x-y) < tol*max(1, abs(x), abs(y)), (x, y)


def physical_amplitude(k, ell, diff, r):
    """Real S_0 amplitude from (k,ell) to (k+diff,ell+diff)."""
    tangent = math.tanh(r)
    co = 1/math.cosh(r)
    terms = []
    for j in range(max(0,-diff), min(k,ell)+1):
        combs = math.comb(k,j)*math.comb(ell,j)*math.comb(k+diff,diff+j)*math.comb(ell+diff,diff+j)
        terms.append((-1)**j*math.sqrt(combs)*tangent**(2*j+diff)*co**(k+ell-2*j+1))
    return sum(terms)


def model(r, n, delta):
    s2 = math.sinh(r)**2
    u = 1+s2*(1-cmath.exp(1j*delta))
    y = abs(u)
    # Stable y-1 from y^2-1 near the close phase hypotheses.
    change = 4*(s2+1)*s2*math.sin(delta/2)**2/(y+1)
    a = 1/(1+(n+1)*change)
    b = (1-n*change)/(1+(n+1)*change)*u/y
    return u, a, b


def check_overlap():
    for r,delta in ((.23,.41),(.66,-.29),(.57,1.1)):
        u,a,b = model(r,.7,delta)
        squeeze = math.asinh(2*math.sinh(r)*math.cosh(r)*abs(math.sin(delta/2)))
        for k in (0,1,3):
            total = 0j
            thermal_n = .7
            lmbda = thermal_n/(1+thermal_n)
            for ell in range(48):
                diagonal = physical_amplitude(k,ell,0,squeeze)
                if ell < 7:
                    # Obtain the same phase overlap directly from photon transition probabilities.
                    amplitudes = [(d,physical_amplitude(k,ell,d,r)) for d in range(-min(k,ell),110)]
                    close(sum(amp*amp for d,amp in amplitudes),1.)
                    direct = sum(amp*amp*cmath.exp(-1j*delta*d) for d,amp in amplitudes)
                    close(direct,(u/abs(u))**(k+ell+1)*diagonal)
                total += (1-lmbda)*lmbda**ell*(u/abs(u))**k*diagonal
            close(total,a*b**k)
            for m in (0,1,3,17,122):
                assert abs(1-b**m) <= abs(1-b)*m+1e-13


def check_adaptive_inequality():
    # Numerically check a cross term between very different, complex entangled inputs.
    _,a,b = model(.88,4.,.09)
    for strength in (.05,.43,1.27):
        x = [cmath.exp(1j*(j+1)*.32)/(j+1)**(1+strength) for j in range(100)]
        y = [cmath.exp(1j*j*j*.031)/(j+1)**1.06 for j in range(100)]
        def normal(vector):
            norm = math.sqrt(sum(abs(e)**2 for e in vector))
            return [e/norm for e in vector]
        x, y = normal(x), normal(y)
        means = [sum(i*abs(v)**2 for i,v in enumerate(row)) for row in (x,y)]
        increment = sum(l.conjugate()*r*a*(b**k-1) for k,(l,r) in enumerate(zip(x,y)))
        assert abs(increment) <= a*abs(b-1)*math.sqrt(means[0]*means[1])+1e-13


def first_permitted(n, k, total_budget=False):
    r = math.asinh(1.)
    _,a,b = model(r,n,2/n)
    limit = math.sqrt(.19)
    cost = a*abs(1-b)*k
    def bound(packets):
        weights = packets if total_budget else (1-a**packets)/(1-a)
        return a**packets-cost*weights
    count = 0
    while bound(count)>limit:
        count += 1
    assert bound(count-1)>limit>=bound(count)
    return count


def check_generator():
    for k in range(6):
        for n in (.2,2,10):
            lmbda = n/(1+n)
            r = .61
            var = 0.
            for ell in range(450):
                var += (1-lmbda)*lmbda**ell*((k+1)*(ell+1)+k*ell)
            close(var*math.cosh(r)**2*math.sinh(r)**2,
                  math.cosh(r)**2*math.sinh(r)**2*((2*n+1)*k+n+1))


def check_storage():
    for n in (.7,3,100,1000):
        u,_,_ = model(math.asinh(1.),n,1/n)
        common = abs(u)**(-2)/(1+n*(1-1/u.conjugate()))
        if n < 10:
            lmbda = n/(1+n)
            series = sum((1-lmbda)*lmbda**j*u.conjugate()**(-1-j)/u for j in range(180))
            close(common,series)
        if n == 1000:
            prob = (1+abs(common.imag))/2
            success = sum(math.comb(9,k)*prob**k*(1-prob)**(9-k) for k in range(5,10))
            close(success,.9507799421343226)
            return success


def check_redistribution():
    for n,epsilon in ((.35,.07),(.8,.13),(1.3,.23),(1000,.001)):
        h = 8*math.sin(epsilon)**2
        corr = 1/math.sqrt((1+2*h)*(1+2*h*((n+1)**2+n*n)))
        if n < 5:
            t = math.asinh(math.sqrt(h))
            lmbda = n/(n+1)
            # Tag total m on paper, split into binomial signal and idler occupations,
            # then average the twice-squeezed diagonal giving their parity product.
            value = 0.
            for m in range(68):
                split = sum(math.comb(m,k)*physical_amplitude(k,m-k,0,2*t)
                            for k in range(m+1))/2**m
                value += (1-lmbda)*lmbda**m*split
            close(value,corr,2e-8)
        else:
            success = 1-.5*((1+corr)/2)**5
            close(success,.9651545925544845)
            return success


if __name__ == '__main__':
    check_overlap()
    check_generator()
    check_adaptive_inequality()
    rows = [(100,0,21,21),(100,1,6,6),(1000,0,208,208),(1000,1,52,48),(1000,4,16,16)]
    for thermal,seed,per_packet,total in rows:
        assert first_permitted(thermal,seed)==per_packet
        assert first_permitted(thermal,seed,True)==total
    success = check_storage()
    redistribution = check_redistribution()
    print(f'Fock, adaptive, seed and comparator checks passed. Storage {success:.8%}, redistribution {redistribution:.8%}.')
