"""Detuning of closed force loops, their motional record, and a finite search."""
import math
import numpy as np


def histories(offset, drives):
    d = np.asarray(offset, dtype=float)
    angle = 2*np.pi*d
    sinc = np.sinc(d)
    one = sinc*np.exp(.5j*angle)
    # Use the series for 1-sin(z)/z near zero to retain the self-phase slope.
    self_phase = np.zeros_like(angle)
    large = abs(angle) > .02
    self_phase[large] = (angle[large]-np.sin(angle[large])) / angle[large]**2
    small = angle[~large]
    self_phase[~large] = small/6-small**3/120+small**5/5040
    path = np.zeros_like(angle, dtype=complex)
    phase = np.zeros_like(angle)
    for j, drive in enumerate(drives):
        step = drive*one*np.exp(1j*j*angle)
        phase += abs(drive)**2*self_phase + np.imag(step*path.conj())
        path += step
    return path, phase


def arc_integral(drives):
    z, power, dose = 0j, 0., 0.
    for a in drives:
        # Integral of |z+t*a|² over a unit interval.
        dose += abs(z)**2 + (z*a.conjugate()).real + abs(a)**2/3
        power += abs(a)**2
        z += a
    assert abs(z) < 1e-14
    return dose, power


def find_bin(m, h, error, thermal, drives):
    alpha, phase = histories(h+error-np.arange(m), drives)
    differences = alpha[:, None]-alpha[None, :]
    phases = phase[:, None]-phase[None, :]+np.imag(alpha[:, None]*alpha.conj()[None, :])
    kernel = np.exp(1j*phases-(thermal+.5)*abs(differences)**2)
    rho = np.full((m,m), 1/m, dtype=complex)
    for _ in range(round(np.pi*np.sqrt(m)/4)):
        sigma = kernel*rho
        means = sigma.mean(axis=0)
        rho = sigma-2*means[None, :]-2*means.conj()[:, None]+4*means.mean().real
    assert abs(np.trace(rho)-1) < 1e-12
    return rho[h,h].real


if __name__ == "__main__":
    square = np.sqrt(np.pi/2)*np.array([1,1j,-1,-1j])
    composite = np.concatenate([square,-square])/np.sqrt(2)
    for label, drives in (("square",square),("opposite squares",composite)):
        dose, power = arc_integral(drives)
        tiny = 1e-5
        path, phase = histories(np.array([-tiny,0,tiny]), drives)
        slope = (phase[2]-phase[0])/(4*np.pi*tiny)
        assert abs(slope+dose) < 1e-6
        assert abs(phase[1]-np.pi) < 1e-12 and np.pi**2 <= dose*power
        print(f"{label}: energy-time integral={dose:.9f}, pulse power integral={power:.9f}, "
              f"phase slope per bin offset={2*np.pi*slope:.9f}")
        if label == "opposite squares":
            assert abs(path[2])/tiny < .02
        for thermal in (0,10):
            for error in (0.,.005,.01,.025,.05):
                slips = (error, -error) if error else (0.,)
                results = [find_bin(64,h,slip,thermal,drives) for slip in slips for h in range(64)]
                print(f" M=64 N={thermal:2d} offset={error:.3f}: worst={min(results):.8f}")
                if error == 0:
                    assert abs(min(results)-.967602824) < 1e-8
    print("Continuous-force histories, detuning slopes, motional closure and finite search checked.")
