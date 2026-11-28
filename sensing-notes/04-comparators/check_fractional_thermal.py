"""Check passive precession, six invariant probabilities and fractional-dwell costs."""

from cmath import exp, tanh
from itertools import product
from math import atanh, cos, isclose, log, pi, sin, sqrt


LOW, HIGH = 1/3, 31/33
RATE_TIME = -62*log(.994)/3


def components(u0, dwell, shift):
    log_temp, log_rate, log_short_survival = shift
    u = tanh(atanh(u0)*exp(-log_temp))
    loss = RATE_TIME*dwell*exp(log_rate)/u
    e = exp(-loss)
    b = .15**dwell*exp(log_short_survival-loss/2)
    return b, e, u*(1-e)


def six_probabilities(dwell, shift):
    # One full free-precession turn per base dwell at the lower gap.
    b, e, s = components(LOW,dwell,shift)
    phi = 2*pi*dwell
    f, a = (1+e+2*b*cos(phi))/4, (1+e-2*b*cos(phi))/4
    up, down = (1-e+s)/4, (1-e-s)/4
    triplet = 1-f
    coherence_squared = s*s/16 + b*b*sin(phi)**2/4
    j0 = (a*a+2*up*down)/3
    j1 = a*(up+down)+up*down
    return [f*f, f*triplet+coherence_squared, f*triplet-coherence_squared,
            j0, j1, triplet*triplet-j0-j1]


def long_probabilities(dwell, shift):
    _, _, s = components(HIGH,dwell,shift)
    p = (1-s*s)/4
    return [p,1-p]


def coupled_output(dwell, angle, azimuth):
    # Choi output from applying the channel to the probe half of (|01>-|10>)/sqrt(2).
    # Passive evolution maps |0><1| to B exp(-i phi)|0><1|.
    b,e,s = (v.real for v in components(LOW,dwell,(0,0,0)))
    phi = 2*pi*dwell
    diagonal = [(1-e+s)/4,(1+e+s)/4,(1+e-s)/4,(1-e-s)/4]
    rho = [[diagonal[i] if i==j else 0 for j in range(4)] for i in range(4)]
    rho[1][2] = -b*exp(-1j*phi)/2
    rho[2][1] = rho[1][2].conjugate()
    # Rotate the axis. For a probe-reference singlet the Choi output rotates as U x U.
    turn = [[cos(angle),-exp(-1j*azimuth)*sin(angle)],
            [exp(1j*azimuth)*sin(angle),cos(angle)]]
    total = [[turn[i//2][j//2]*turn[i%2][j%2] for j in range(4)] for i in range(4)]
    rotated = [[sum(total[i][k]*rho[k][l]*total[j][l].conjugate()
                    for k,l in product(range(4),repeat=2)) for j in range(4)] for i in range(4)]
    h = 1/sqrt(2)
    basis = ([0,h,-h,0],[0,h,h,0],[1,0,0,0],[0,0,0,1])
    return [[sum(basis[i][k]*rotated[k][l]*basis[j][l] for k,l in product(range(4),repeat=2))
             for j in range(4)] for i in range(4)]


def projector_probabilities(rho):
    def born(terms):
        return sum(a*b*rho[i][k]*rho[j][l] for i,j,a in terms for k,l,b in terms).real
    def exchange(i,j,sign):
        return born([(i,j,1/sqrt(2)),(j,i,sign/sqrt(2))])
    probs = [born([(0,0,1)])]
    probs.extend(sum(exchange(0,j,sign) for j in (1,2,3)) for sign in (1,-1))
    probs.append(born([(2,3,1/sqrt(3)),(3,2,1/sqrt(3)),(1,1,-1/sqrt(3))]))
    probs.append(sum(exchange(i,j,-1) for i,j in ((1,2),(1,3),(2,3))))
    return probs+[1-sum(probs)]


def rate(short, count):
    # Only one unknown transverse survival is relevant: the long singlet probability
    # depends only on the polarization. Both log-temperature and log-coupling are fitted.
    matrix = [[0.]*3 for _ in range(3)]
    for probabilities,dwell,pairs in ((six_probabilities,short,count),(long_probabilities,20,1)):
        p = [z.real for z in probabilities(dwell,(0,0,0))]
        grads = []
        for i in range(3):
            step=[0.]*3
            step[i]=1e-20j
            grads.append([z.imag/1e-20 for z in probabilities(dwell,step)])
        for i,j in product(range(3), repeat=2):
            matrix[i][j] += pairs*sum(x*y/z for x,y,z in zip(grads[i],grads[j],p))
    t,a,b = matrix[0]
    c,d,e = matrix[1][1],matrix[1][2],matrix[2][2]
    return (t-(e*a*a-2*a*b*d+c*b*b)/(c*e-d*d))/(short*count+20)


if __name__ == "__main__":
    for dwell in (1/3,.5,1):
        target = six_probabilities(dwell,(0,0,0))
        for angle,azimuth in ((0,0),(.37,1.06),(.8,-.6)):
            rho = coupled_output(dwell,angle,azimuth)
            measured = projector_probabilities(rho)
            assert all(isclose(p,q.real,abs_tol=1e-13) for p,q in zip(measured,target))
            if angle==0:
                b,_,s = components(LOW,dwell,(0,0,0))
                assert abs(rho[0][1]-(s/4+1j*b*sin(2*pi*dwell)/2)) < 1e-13
    print("Six rotation-invariant outputs checked at full, half and one-third turns.")
    for short,count,expected in ((.5,10,.0109037419802009),(1/3,14,.0110565750855674)):
        result = rate(short,count)
        assert isclose(result,expected,rel_tol=2e-12)
        print(f"{count} short low-gap pairs at {short:g}t plus one high-gap pair at 20t:"
              f" exposure {count*short+20:.8f} units, information {result:.11f} per unit.")
