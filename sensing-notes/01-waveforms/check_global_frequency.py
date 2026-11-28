"""Check the wide-band estimator under bounded angle errors and replay its constants."""
from itertools import product
from math import atan2, ceil, cos, e, floor, log, log2, pi, sin


def principal(angle):
    return atan2(sin(angle), cos(angle))


def unwrap(angles):
    estimate = angles[0]
    for angle in angles[1:]:
        winding = floor((2*estimate-angle)/(2*pi) + 0.5)
        estimate = angle + 2*pi*winding
    return estimate


def coarse_schedule(width, diffusion, beta, amplitude):
    t_star = 1/(2*diffusion)
    levels = max(0, ceil(log2(4*width*t_star/pi)))
    plan = []
    for j in range(levels+1):
        time = t_star*2**(j-levels)
        budget = beta*2**(-(levels-j+2))
        shots = ceil(32*log(4/budget)/amplitude**2)
        plan.append((time, budget, shots))
    return plan


if __name__ == "__main__":
    d, eta, visibility = 128, 0.8, 0.9
    shots = ceil(4*e/(eta*visibility**2*cos(0.5)**2*0.1**2))
    ordinary = d*(0.1**-2 - pi**2)/2
    assert shots == 2179 and abs(ordinary-5768.34531833) < 1e-6
    print(f"Global RMS 0.1D: {shots} switch pairs, {shots/2}/D versus >= {ordinary:.6f}/D")
    amplitude, beta = eta*visibility/e**0.5, 0.1
    for width in (0.7, 2.1, 9.2, 120):
        plan = coarse_schedule(width, 1, beta, amplitude)
        assert width*plan[0][0] <= pi/4
        assert sum(budget for _, budget, _ in plan) <= beta/2
        actual_cost = 2*sum(time*m for time, _, m in plan)
        assert actual_cost <= 2*(1+32*(log(16/beta)+log(2))/amplitude**2)
        for i in range(41):
            omega = (i/20-1)*width
            for signs in product((-1, 1), repeat=len(plan)):
                angles = [principal(omega*t + s*pi/6) for (t, _, _), s in zip(plan, signs)]
                assert abs(unwrap(angles) - omega*plan[-1][0]) <= pi/6 + 2e-14
    print("All wrap branches correct for tested widths and every tested extreme angular error sequence.")
