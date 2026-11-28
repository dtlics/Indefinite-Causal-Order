"""Joint ordinary readout for concealed-axis Davies thermometry. Standard library only."""
from cmath import exp, tanh
from math import atanh, isclose, log, sqrt


LOW, HIGH = 1 / 3, 31 / 33
RATE_TIME = -62 * log(.994) / 3


def channel(gap, dwell, shift):
    log_temp, log_coupling, log_dephasing = shift
    u = tanh(atanh(gap) * exp(-log_temp))
    relaxation = RATE_TIME * dwell * exp(log_coupling) / u
    e = exp(-relaxation)
    b = exp(dwell * (log(.15) + log_dephasing) - relaxation / 2)
    return b, e, u * (1 - e)


def outcomes(kind, gap, dwell, shift):
    b, e, s = channel(gap, dwell, shift)
    if kind in ('singlet', 'mixed'):
        p = (1 - s*s + (2*b*b + e*e if kind == 'singlet' else 0)) / 4
        return [p, 1 - p]
    f, a, up, down = (1+2*b+e)/4, (1-2*b+e)/4, (1+s-e)/4, (1-s-e)/4
    triplet = a + up + down
    j0, j1 = (a*a+2*up*down)/3, a*up+a*down+up*down
    return [f*f, f*triplet+(s/4)**2, f*triplet-(s/4)**2,
            j0, j1, triplet**2-j0-j1]


def check_projectors():
    # Basis of each Choi output is S,T0,T+,T-. Evaluate normalized coupled vectors.
    for gap, dwell in ((LOW, 1), (HIGH, 1), (HIGH, 25)):
        b, e, s = (v.real for v in channel(gap, dwell, (0, 0, 0)))
        diag = [(1+2*b+e)/4, (1-2*b+e)/4, (1+s-e)/4, (1-s-e)/4]
        rho = [[diag[i] if i == j else 0. for j in range(4)] for i in range(4)]
        rho[0][1] = rho[1][0] = s/4
        def born(terms):
            return sum(a*c*rho[i][k]*rho[j][l] for i,j,a in terms for k,l,c in terms)
        def exchange(i,j,sign):
            return born([(i,j,1/sqrt(2)), (j,i,sign/sqrt(2))])
        values = [born([(0,0,1)])]
        values.extend(sum(exchange(0,j,sign) for j in (1,2,3)) for sign in (1,-1))
        values.append(born([(2,3,1/sqrt(3)), (3,2,1/sqrt(3)), (1,1,-1/sqrt(3))]))
        values.append(sum(exchange(i,j,-1) for i,j in ((1,2),(1,3),(2,3))))
        values.append(1-sum(values))
        expected = outcomes('joint', gap, dwell, (0,0,0))
        assert all(isclose(p, q.real, abs_tol=1e-13) for p,q in zip(values, expected))


def rate(long_input):
    matrix = [[0.]*3 for _ in range(3)]
    for kind,gap,dwell,pairs in [('joint',LOW,1,7), ('joint',HIGH,1,2), (long_input,HIGH,25,1)]:
        probabilities = outcomes(kind, gap, dwell, (0,0,0))
        gradients = []
        for index in range(3):
            shift = [0.]*3
            shift[index] = 1e-20j
            gradients.append([z.imag/1e-20 for z in outcomes(kind,gap,dwell,shift)])
        for i in range(3):
            for j in range(3):
                matrix[i][j] += pairs*sum(a*b/p.real for a,b,p in
                                          zip(gradients[i], gradients[j], probabilities))
    top, a, b = matrix[0]
    c, d, e = matrix[1][1], matrix[1][2], matrix[2][2]
    return (top - (e*a*a - 2*d*a*b + c*b*b)/(c*e-d*d))/34


if __name__ == '__main__':
    check_projectors()
    for setting, target in [('singlet', .009247398112191458), ('mixed', .009221244839136278)]:
        result = rate(setting)
        assert isclose(result, target, rel_tol=1e-10)
        print(f'Short joint Bell-pair readouts and long {setting} input: {result:.12f} per 2t.')
