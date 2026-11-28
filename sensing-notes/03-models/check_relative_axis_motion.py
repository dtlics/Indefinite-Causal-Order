"""Rigid rotating plates, a fully informed serial scanner, and a single-photon readout."""
import cmath
import math
from statistics import NormalDist


def column(phi1, phi2, eta):
    # Output column for circular b under B(phi2) B(phi1).
    c, s = math.sqrt(1-eta), math.sqrt(eta)
    return c*s*(cmath.exp(1j*phi1)+cmath.exp(1j*phi2)), c*c-s*s*cmath.exp(1j*(phi1-phi2))


def gaussian_min(eps, rms_axis_degrees, confidence=.95):
    sigma = 2*math.radians(rms_axis_degrees)
    return math.ceil((1+(NormalDist().inv_cdf(confidence)*sigma/eps)**2)/2)


def vote_error(trials, bias):
    p = (1+bias)/2
    return sum(math.comb(trials,j)*p**j*(1-p)**(trials-j) for j in range(trials//2+1))


def grouped(eps, visibility, survival):
    best = (math.inf,0,0,0.)
    for length in range(1, math.ceil(math.pi/(4*eps))+1):
        # An erased group costs its full allocation and gets a fair-coin guess.
        bias = (visibility*survival)**length*math.sin(2*length*eps)
        err, central, groups = (1-bias)/2, 1., 1
        while err > .05 and groups*length < min(best[0],5000):
            k = (groups-1)//2
            central *= (2*k+1)/(2*(k+1))*(1-bias*bias)
            err -= .5*bias*central
            groups += 2
        if err <= .05 and length*groups < best[0]:
            best = length*groups,length,groups,err
    return best


if __name__ == "__main__":
    eps = .01
    for h in (-1,1):
        for phi in (-.32,.57):
            for d in (-2.2,.04,2.5):
                delta = math.pi+h*eps
                for eta in (.5,1):
                    a0,b0 = column(phi,phi+d+delta,eta)
                    a1,b1 = column(phi+delta,phi+d,eta)
                    if eta == 1:
                        assert abs(b0*b1.conjugate()-cmath.exp(-2j*h*eps)) < 1e-13
                    else:
                        w = cmath.exp(-1j*h*eps)
                        measured = b0*b1.conjugate()-a0*a1.conjugate()
                        predicted = ((1+w)*math.cos(eps)+(w-1)*math.cos(d))/2
                        assert abs(measured-predicted) < 1e-13
    for rms in (.5,1,2,5,10):
        print(f"rms rotation {rms:g} degrees/slot: informed scanner >= {gaussian_min(eps,rms)} packets")
    for v,eta in ((1,1),(.995,1),(.995,.999),(.995,.99)):
        packet_count,length,groups,error = grouped(eps,v,eta)
        print(f"V={v} eta={eta} scheduled packets={packet_count}, length={length}, "
              f"groups={groups}, success={1-error:.8f}")
        assert abs(vote_error(groups, (v*eta)**length*math.sin(2*length*eps))-error) < 1e-10
    assert grouped(eps,1,1)[0] == 56
    # Interfering the two Bell paths at a single clock time cancels absolute angle.
    for phi in (.21,-1.7):
        delta = math.pi+eps
        relative = (cmath.exp(1j*phi)*cmath.exp(-1j*(phi+delta)))**2
        assert abs(relative-cmath.exp(-2j*eps)) < 1e-12
    print("Jones columns, branch phases, ordinary simulation budget and noisy decisions passed.")
