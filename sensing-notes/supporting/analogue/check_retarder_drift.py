"""Chronological discrimination with calibrated orientation jitter or angular diffusion."""
import math
import random


def lower_budgets(n, eps, eta, rms_axis_deg):
    z = 4*eta*(1-eta)*math.sin(eps)**2
    a = math.log1p(n*z/(1+math.sqrt(1-z)))
    sigma = 2*math.radians(rms_axis_deg)
    b = (eps/sigma)**2
    return math.ceil(-math.log(.19)/(2*a+b)), math.ceil((-math.log(.19)+b)/(2*a+b))


def test_jitter_simulator():
    rng = random.Random(71)
    eps = .03
    for h in (-1,1):
        phi = rng.uniform(-math.pi,math.pi)
        last_choice = 1
        y = phi + h*eps*last_choice
        for step in range(200):
            # A history-dependent classical choice can feed the recursive simulator.
            choice = int(math.cos(y+step) > 0)
            diff = choice-last_choice
            noise = rng.gauss(0,.12)
            fresh_gauss = rng.gauss(0,.12)
            bearing_sign = h*eps+noise
            simulated_increment = diff*bearing_sign if diff else fresh_gauss
            # plus/minus an independent centered normal has the original increment law
            true_increment = diff*noise if diff else fresh_gauss
            phi += true_increment
            y += simulated_increment
            assert abs(math.sin(y-(phi+h*eps*choice))) < 2e-13
            last_choice = choice


if __name__ == "__main__":
    test_jitter_simulator()
    for angle in (15,5,2,1,.5,.25,.1,.075,.05):
        print(f"RMS physical angle {angle:g} deg, iid / Brownian minimum: "
              f"{lower_budgets(1000,.001,.5,angle)}")
    assert lower_budgets(1000,.001,.5,1)==(913,913)
    assert lower_budgets(1000,.001,.5,.1)[0]==20
    print("Thermal pure-program and wrapped Gaussian phase-program bounds checked.")
