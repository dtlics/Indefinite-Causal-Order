"""Check the spatial SWAP receiver on the full four-level Lindblad dimer.

Python 3, standard library. Energies and rates are multiplied by the dwell
time. The switch calculation swaps basis indices, evolves density operators
across the gap, and traces the two bath sites after the second contact.
"""

from cmath import exp
from itertools import product
from math import ceil, comb, cos, exp as real_exp, log, log1p, sin, sqrt


def close(x, y, tol=8e-13):
    assert abs(x-y) < tol, (x, y)


def matrix_unit(i, j):
    return [complex((k, l) == (i, j)) for k, l in product(range(4), repeat=2)]


def evolve(source, h, coupling, hop_rate, noise, phase):
    # Basis 00,01,10,11. Both directed hopping jumps have rate hop_rate.
    jump_eigenvalue = (1, 0, 0, 1 if h == 0 else -1)
    energy = (0, 0, 0, phase)
    def generator(rho):
        result = [0j]*16
        for i, j in product(range(4), repeat=2):
            one_i, one_j = int(i in (1, 2)), int(j in (1, 2))
            v = rho[4*i+j]
            result[4*i+j] = (-1j*(energy[i]-energy[j]) - hop_rate*(one_i+one_j)/2
                              - noise*(jump_eigenvalue[i]-jump_eigenvalue[j])**2)*v
            if one_i:
                result[4*i+j] -= 1j*coupling*rho[4*(3-i)+j]
            if one_j:
                result[4*i+j] += 1j*coupling*rho[4*i+(3-j)]
            if one_i and i == j:
                result[4*i+j] += hop_rate*rho[4*(3-i)+(3-i)]
        return result

    # Exponentiate L acting on this matrix unit, independently of the reduced
    # analytic solution. Small dimensionless parameters keep the series short.
    state, term = list(source), list(source)
    for k in range(1, 90):
        term = [v/k for v in generator(term)]
        state = [s+v for s, v in zip(state, term)]
        if max(map(abs, term)) < 1e-17:
            break
    else:
        raise ArithmeticError('matrix exponential did not converge')
    return state


def bath_map(h, coupling, hop_rate, noise, phase):
    return {(x, y): evolve(matrix_unit(x, y), h, coupling, hop_rate, noise, phase)
            for x, y in product(range(4), repeat=2)}


def swap(register, site):
    result = list(register)     # probe, left, right
    result[0], result[site+1] = result[site+1], result[0]
    return result


def routed_state(channel, oriented_fraction, return_to_same=False):
    # Input cat: c=0,probe=1 vs c=1,probe=0. If charge conservation is
    # required, a protected reference contains c excitations in each branch.
    # It remains with the control and is included in each logical basis ket.
    out = [0j]*16
    for l, r, weight in ((0, 1, oriented_fraction), (1, 0, 1-oriented_fraction)):
        for c, d in product(range(2), repeat=2):
            p, left, right = swap((1-c, l, r), c)
            q, left2, right2 = swap((1-d, l, r), d)
            column = channel[2*left+right, 2*left2+right2]
            for x, y in product(range(4), repeat=2):
                late_ket = c if return_to_same else 1-c
                late_bra = d if return_to_same else 1-d
                ket = swap((p, x//2, x%2), late_ket)
                bra = swap((q, y//2, y%2), late_bra)
                if ket[1:] == bra[1:]:
                    out[4*(2*c+ket[0])+2*d+bra[0]] += weight*column[4*x+y]/2
    return out


def tagged_local_clocks(channel, f, anticorrelated):
    # Separate stationary pickups start with occupations 1 and 0. Clock 0
    # means early and 1 means late. Include all four timing histories when
    # independent clocks are used and postselect the final pickup values 01.
    times = [(0,1), (1,0)] if anticorrelated else list(product(range(2), repeat=2))
    def visits(bath, pickups, clock, stage):
        bath, pickups = list(bath), list(pickups)
        for j in (0,1):
            if clock[j] == stage:
                bath[j], pickups[j] = pickups[j], bath[j]
        return bath, pickups
    out = [0j]*16
    for bath, weight in (((0,1),f), ((1,0),1-f)):
        for c, d in product(times, repeat=2):
            left, p = visits(bath, (1,0), c, 0)
            right, q = visits(bath, (1,0), d, 0)
            column = channel[2*left[0]+left[1], 2*right[0]+right[1]]
            for x, y in product(range(4), repeat=2):
                bath1, p1 = visits((x//2,x%2), p, c, 1)
                bath2, p2 = visits((y//2,y%2), q, d, 1)
                if bath1 == bath2 and p1 == p2 == [0,1]:
                    out[4*(2*c[0]+c[1])+2*d[0]+d[1]] += weight*column[4*x+y]/len(times)
    return out


def check_channels(coupling, hop_rate, noise, phase):
    channels = [bath_map(h, coupling, hop_rate, noise, phase) for h in (0, 1)]
    # Equality on all matrix units except the double-quantum pair proves
    # equality after arbitrary one-site preparation, including ancillas.
    # For unrestricted early input, tracing either site makes any remaining
    # difference vanish, establishing the complementary late-contact bound.
    for i, j in product(range(4), repeat=2):
        d = [a-b for a, b in zip(channels[0][i, j], channels[1][i, j])]
        for x, y in product(range(4), repeat=2):
            if ((i, j) not in ((0, 3), (3, 0))) or (x, y) != (i, j):
                close(d[4*x+y], 0)
        for a, b in product(range(2), repeat=2):
            close(sum(d[4*(2*a+k)+2*b+k] for k in (0,1)), 0)
            close(sum(d[4*(2*k+a)+2*k+b] for k in (0,1)), 0)
        for channel in channels:
            close(sum(channel[i, j][5*k] for k in range(4)), int(i == j))
    for h, channel in enumerate(channels):
        rate = 4*h*noise
        coherent = exp(-rate-1j*phase)
        close(channel[3, 0][12], coherent)
        if 4*coupling**2 > (hop_rate/2)**2:
            omega = sqrt(4*coupling**2-(hop_rate/2)**2)
            z = real_exp(-1.5*hop_rate)*(cos(omega)-hop_rate/(2*omega)*sin(omega))
            close(channel[2, 2][5], (1-z)/2)
        hop = channel[2, 2][5].real
        for f, stay in product((0., .2, .5, .85, 1.), (False, True)):
            state = routed_state(channel, f, return_to_same=stay)
            background = 1-hop if stay else hop
            close(sum(state[5*k] for k in range(4)), 1.)
            # Logical basis |c=0,probe=1> and |c=1,probe=0>.
            close(state[5]+state[10], f+(1-f)*background)
            close(2*state[6], f*coherent+(1-f)*background)
            if phase == 0:
                close((state[5]+state[10])/2-state[6].real, f*(1-real_exp(-rate))/2)
        for f, correlated in product((0., .5, 1.), (False, True)):
            tagged = tagged_local_clocks(channel, f, correlated)
            odd_weight = 1. if correlated else .5
            close(tagged[5]+tagged[10], odd_weight*f)
            close(2*tagged[6], odd_weight*f*coherent)
            # Directly average the two local measurements XX and YY. Their
            # mean keeps the odd-bin coherence and cancels any EE/LL term.
            xx = sum(tagged[4*i+(3-i)] for i in range(4))
            yy = -tagged[3]+tagged[6]+tagged[9]-tagged[12]
            close((xx+yy)/2, odd_weight*f*coherent.real)
    return channels[0][2, 2][5].real


def tails(n, threshold, p0, p1):
    false_alarm = sum(comb(n,j)*p0**j*(1-p0)**(n-j) for j in range(threshold,n+1))
    miss = sum(comb(n,j)*p1**j*(1-p1)**(n-j) for j in range(threshold))
    return false_alarm, miss


def main():
    check_channels(.2, .1, .3, .64)
    check_channels(0., .9, .35, -.74)
    hop = check_channels(.8, .3, .5, 0.)
    survival = (1+hop)/2
    p_dark = (1-real_exp(-2))/4
    assert ceil(.9/(.01*(1-real_exp(-2)))) == 105
    n = ceil(log(.05)/log1p(-p_dark))
    assert n == 13
    print(f'Transfer probability {hop:.9f}; logical-sector probability {survival:.9f}.')
    print(f'Ideal stationary dimer: dark p0=0, p1={p_dark:.9f}; '
          f'{n} packets, miss {(1-p_dark)**n:.9f}.')
    vis, eta = .9, .8
    p0, p1 = [eta*((1+hop)-vis*(v+hop))/4 for v in (1., real_exp(-2))]
    false_alarm, miss = tails(40, 4, p0, p1)
    assert false_alarm < .05 and miss < .05
    assert all(max(tails(k, h, p0, p1)) > .05 for k in range(1,40) for h in range(1,k+1))
    print(f'With visibility {vis} and efficiency {eta}: dark p0={p0:.9f}, p1={p1:.9f}; '
          f'4 or more in 40 gives false alarm {false_alarm:.9f}, miss {miss:.9f}.')
    q0, q1 = [eta*(1-vis*v)/4 for v in (1., real_exp(-2))]
    e0, e1 = tails(34, 3, q0, q1)
    assert max(e0,e1) < .05
    assert ceil(log(.05)/log1p(-p_dark/2)) == 27
    p_protected, p_broadened = (1+.25)/2, (1+.25*real_exp(-2))/2
    e_broadened, e_protected = tails(230,132,p_broadened,p_protected)
    assert max(e_broadened,e_protected) < .05
    print(f'Separate opposite-bin clocks: 13 ideal; with visibility/erasures, 3 in 34 '
          f'gives errors {e0:.9f}, {e1:.9f}. Independent ideal clocks: '
          f'27 with a joint Bell readout; 230 with local readouts, errors '
          f'{e_protected:.9f}, {e_broadened:.9f}.')
    print('Both gap maps, ordinary late marginals, mobile and fixed-position arms, '
          'all four local clock histories, stationary and polarized preparations passed.')


if __name__ == '__main__':
    main()
