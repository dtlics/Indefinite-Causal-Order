"""Recoil, rate conversion and ideal ordinary motional readouts for the ion example."""

from cmath import exp as phase
from math import comb, cos, erf, exp, pi, sin, sqrt


def equal_prior_error(shots, plus, minus):
    """Exact classical binary likelihood test for independent count data."""
    return sum(comb(shots, k) * min(plus**k * (1-plus)**(shots-k),
                                     minus**k * (1-minus)**(shots-k))
               for k in range(shots+1)) / 2


def shots_required(plus, minus):
    return next(n for n in range(1, 1000) if equal_prior_error(n, plus, minus) <= 0.05)


def main():
    hbar = 1.054571817e-34
    atomic_mass = 1.66053906660e-27
    charge = 1.602176634e-19
    mass = 171*atomic_mass
    frequency = 800_000
    omega = 2*pi*frequency
    tau = 5*pi/(2*omega)
    gyro = omega/5
    zpf = sqrt(hbar/(2*mass*omega))
    eta_one = 4*pi/355e-9*zpf
    eta_goal = sqrt(pi/8)
    # An uninterrupted train of identically signed physical impulses rotates in phase space.
    separation = 12e-9
    eta_train = eta_one*abs(sum(phase(1j*omega*n*separation) for n in range(3)))
    assert abs(eta_train-eta_one*(1+2*cos(omega*separation))) < 1e-12
    assert eta_one < eta_goal < eta_train
    print(f"x_zpf={zpf*1e9:.4f} nm, eta_1={eta_one:.6f}, eta_3={eta_train:.6f}, projection={eta_goal/eta_train:.5f}")
    print(f"tau={tau*1e6:.5f} us, Omega={gyro:.3f} rad/s, magnetic equivalent={2*mass*gyro/charge:.6f} T")
    for nbar in (0, 0.10, 0.15):
        chi = 2*eta_goal**2
        d = exp(-(2*nbar+1)*chi)*sin(chi)
        ideal_timebin = shots_required((1+d)/2, (1-d)/2)
        ny = next(n for n in range(1, 100) if (1+erf(2*eta_goal*sqrt(n/(2*(2*nbar+1)))))/2 >= 0.95)
        p0_plus = 1/(1+nbar)
        p0_minus = p0_plus*exp(-4*eta_goal**2/(1+nbar))
        nr = shots_required(p0_plus, p0_minus)
        print(f"nbar={nbar:.2f}: switch packets={ideal_timebin}, y quadrature={ny}, "
              f"displaced vacuum test={nr} (success {1-equal_prior_error(nr,p0_plus,p0_minus):.8f})")
    chi = 2*eta_goal**2
    origin_slope = chi*exp(-chi)*tau
    print(f"small-rate slope={origin_slope:.10g} s/rad; 300 rad/s contrast={exp(-chi)*sin(chi*sin(300*tau)):.9f}")
    # Normalize the coherent displacement and check signed outputs and chiral Ramsey overlap.
    for sign in (-1, 1):
        x = 1j*eta_goal*phase(-1j*omega*tau)*cos(sign*gyro*tau)
        y = -1j*eta_goal*phase(-1j*omega*tau)*sin(sign*gyro*tau)
        assert abs(x) < 1e-14 and abs(y+sign*eta_goal) < 1e-14
    assert abs((1+phase(2j*gyro*tau))/2) < 1e-14
    print("ideal two-copy homodyne success", (1+erf(2*eta_goal))/2)


if __name__ == "__main__":
    main()
