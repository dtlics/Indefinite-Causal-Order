"""Verify a forward-time spin dwell scan, retarded response and circular line rates.

Run with Python 3. The Fourier convention is exp(+i nu t), Z=diag(1,-1),
and the retarded response uses a perturbation H'=-fW. Units have hbar=1.
"""

from cmath import exp
from math import comb, cos, exp as real_exp, pi, sin, sqrt


I = ((1, 0), (0, 1))
ANGLES = tuple(pi/4 + j*pi/2 for j in range(4))


def times(a, b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))


def adjoint(a):
    return tuple(tuple(a[j][i].conjugate() for j in range(2)) for i in range(2))


def add(a, b, first=1, second=1):
    return tuple(tuple(first*a[i][j] + second*b[i][j] for j in range(2))
                 for i in range(2))


def free(phase):
    return ((exp(-0.5j*phase), 0), (0, exp(0.5j*phase)))


def transverse(angle):
    return ((0, exp(-1j*angle)), (exp(1j*angle), 0))


def evolved(operator, phase):
    rotation = free(phase)
    return times(adjoint(rotation), times(operator, rotation))


def expectation(a, pol):
    return ((1+pol)*a[0][0] + (1-pol)*a[1][1])/2


def close(a, b, tol=3e-11):
    assert abs(a-b) < tol, (a, b)


def two_contact(first, second, phases, final_phase):
    # All forward propagation, including the idle part after the later pulse.
    early, late = phases
    return times(free(final_phase-late), times(second, times(
        free(late-early), times(first, free(early)))))


def port_overlap(th, pol, phases_ab, phases_ba, final_phase):
    a, b = transverse(0), transverse(th)
    ab = two_contact(a, b, phases_ab, final_phase)
    ba = two_contact(b, a, phases_ba, final_phase)
    return expectation(times(adjoint(ab), ba), pol)


def scan(difference, angular_frequency, th, pol):
    # Both branch intervals are positive even when the signed dwell is negative.
    base = 1.1 + abs(difference)
    ab = (0.19, 0.19+base)
    ba = (0.37, 0.37+base+difference)
    end = max(ab[1], ba[1]) + 0.41
    phases_ab = tuple(angular_frequency*t for t in ab)
    phases_ba = tuple(angular_frequency*t for t in ba)
    return port_overlap(th, pol, phases_ab, phases_ba, angular_frequency*end)


def check_direct_response():
    # Nonuniform angles and populations expose a spurious complex conjugation.
    for th, pol, omega in ((0.17, .32, .83), (1.1, -.76, 1.52),
                           (-.9, .43, 2.04)):
        a, b = transverse(0), transverse(th)
        w = times(a, times(b, a))
        for t in (0., .14, 1.36, 2.43):
            bw = expectation(times(evolved(b, omega*t), w), pol)
            wb = expectation(times(evolved(w, omega*t), b), pol)
            close(scan(t, omega, th, pol), wb)
            close(scan(-t, omega, th, pol).conjugate(), bw)
            comm = expectation(add(times(evolved(b, omega*t), w),
                                   times(w, evolved(b, omega*t)), 1, -1), pol)
            close(1j*comm, 2*scan(-t, omega, th, pol).imag)

    # Fixed four-sector ensemble: compare with a small physical impulsive drive
    # exp(+i f W) and a later ordinary B readout. This fixes the response sign.
    m, lam, omega = -.5, .4, 1.23
    for t in (.14, 1.36, 2.43):
        response = 0.
        for j, th in enumerate(ANGLES):
            pol = m + lam*(-1)**j
            a, b = transverse(0), transverse(th)
            w = times(a, times(b, a))
            def readout(f):
                kick = add(I, w, cos(f), 1j*sin(f))
                total = times(free(omega*t), kick)
                return expectation(times(adjoint(total), times(b, total)), pol)
            delta = 1e-5
            response += (readout(delta)-readout(-delta))/(8*delta)
            close(scan(t, omega, th, pol), expectation(times(evolved(w, omega*t), b), pol))
        close(response, 2*lam*cos(omega*t), 3e-10)


def circular_lines(m, lam):
    # Integrate direct circular correlators over one period. Raising/lowering
    # select different hidden sectors, so all four nonnegative rates are visible.
    ngrid = 36
    lines = {(order, frequency): 0j for order in ('LdL', 'LLd')
             for frequency in (-1, 1)}
    scanned_bw_minus = scanned_wb_plus = 0j
    for index in range(ngrid):
        t = 2*pi*index/ngrid
        for j, th in enumerate(ANGLES):
            pol = m + lam*(-1)**j
            a, b = transverse(0), transverse(th)
            w = times(a, times(b, a))
            plus = add(b, w, 1/sqrt(2), 1j/sqrt(2))
            minus = adjoint(plus)
            for order, left, right in (('LdL', minus, plus), ('LLd', plus, minus)):
                value = expectation(times(evolved(left, t), right), pol)
                for frequency in (-1, 1):
                    lines[order, frequency] += exp(1j*frequency*t)*value/(4*ngrid)
            scanned_bw_minus += exp(-1j*t)*scan(-t, 1, th, pol).conjugate()/(4*ngrid)
            scanned_wb_plus += exp(1j*t)*scan(t, 1, th, pol)/(4*ngrid)
    close(scanned_bw_minus, -1j*lam/2)
    close(scanned_wb_plus, 1j*lam/2)
    for u, first, second in ((1, 'LdL', 'LLd'), (-1, 'LLd', 'LdL')):
        excited = (1+m+u*lam)/2
        close(lines[first, -1], excited)
        close(lines[second, 1], 1-excited)
        close(lines[first, -1]/lines[second, 1], excited/(1-excited))
    if lam == 0:
        boltzmann = (1+m)/(1-m)
        for first, second in (('LdL','LLd'), ('LLd','LdL')):
            close(lines[first, -1], boltzmann*lines[second, 1])
    return lines


def conventional_spin_readout():
    # A π/2 pulse, a full B kick and a direct -X readout. Actual lab times
    # need not be equally spaced; their second difference is the signal delay.
    a = transverse(0)
    quarter_turn = add(I, a, 1/sqrt(2), -1j/sqrt(2))
    m, lam, omega = -.5, .4, 1.71
    for times_aba in ((.1, .69, 1.28), (.2, .61, 1.66), (.4, .99, 1.38)):
        t0, t1, t2 = times_aba
        score = 0j
        for j, th in enumerate(ANGLES):
            total = two_contact(quarter_turn, transverse(th),
                                (omega*t0, omega*t1), omega*t2)
            score -= expectation(times(adjoint(total), times(a, total)),
                                 m+lam*(-1)**j)/4
        close(score, lam*cos(omega*(t2-2*t1+t0)))


def phase_fluctuations():
    # Shared precession over the common interval cancels in each realization.
    # In a disjoint tail, independent unobserved Z phase flips yield an exact
    # dephasing envelope. This broadening alone makes no global Gibbs claim.
    lam, m, omega, rate, dt = .4, -.5, 1.3, .71, .17
    prob_flip = (1-real_exp(-rate*dt))/2
    for common_phase in (-3.2, .76, 8.23):
        for n in (0, 1, 4, 8):
            average = 0j
            for flips in range(n+1):
                tail_phase = omega*n*dt + pi*flips
                weight = comb(n, flips)*prob_flip**flips*(1-prob_flip)**(n-flips)
                end = common_phase+tail_phase+.35
                for j, th in enumerate(ANGLES):
                    score = port_overlap(th, m+lam*(-1)**j, (0, common_phase),
                                         (0, common_phase+tail_phase), end)
                    average += weight*score/4
            close(average, 1j*lam*real_exp(-rate*n*dt)*cos(omega*n*dt))


if __name__ == '__main__':
    check_direct_response()
    circular_lines(-.5, 0.)
    data = circular_lines(-.5, .4)
    close(data['LdL', -1]/data['LLd', 1], 9/11)
    close(data['LLd', -1]/data['LdL', 1], 1/19)
    conventional_spin_readout()
    phase_fluctuations()
    print('Dwell scans, direct response, circular KMS rates, ordinary readout and dephasing verified.')
