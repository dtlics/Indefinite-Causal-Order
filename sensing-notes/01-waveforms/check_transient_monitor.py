"""Check the off-grid finite-burst guarantee with conservative integer arithmetic."""

from fractions import Fraction as F
from math import asin, cos, exp, factorial, log, pi, sin, sqrt
from statistics import NormalDist


PROB = 10 ** 14
MASS = 10 ** 24


def probabilities(angle=F(1,4)):
    def enclosing(values):
        partial = sum(values[:-1])
        return tuple(sorted((partial, partial + values[-1])))

    lo_e, hi_e = enclosing([F(-1, 2) ** k / factorial(k) for k in range(24)])
    lo_s, hi_s = enclosing([(-1) ** k * angle ** (2 * k + 1)
                            / factorial(2 * k + 1) for k in range(14)])
    lo_contrast = F(9, 10) * lo_e * lo_s
    hi_contrast = F(9, 10) * hi_e * hi_s
    high = (F(2, 5) * (1 + lo_contrast), F(2, 5) * (1 + hi_contrast))
    low = (F(2, 5) * (1 - hi_contrast), F(2, 5) * (1 - lo_contrast))
    return high, low


def grid(value, den, upper):
    return (value + (den - 1 if upper else 0)) // den


def null_step(state, up, down, stay, upper):
    lossless = [v * stay for v in state]
    for start, v in enumerate(state):
        lossless[max(0, start - 1)] += down * v
        if start < len(state) - 1:
            lossless[start + 1] += up * v
    return [grid(v, PROB, upper) for v in lossless]


def flag_future(n, threshold, up, down, stay, upper):
    hit = [0] * threshold
    for _ in range(n):
        hit = [grid(stay * hit[j] + down * hit[max(0, j - 1)]
                    + up * (MASS if j + 1 == threshold else hit[j + 1]), PROB, upper)
               for j in range(threshold)]
    return hit


def all_onsets(threshold, upper, bins=2000, full_bins=282):
    high_range, low_range = probabilities()
    def bound(value):
        return grid(value.numerator * PROB, value.denominator, upper)
    high, low = bound(high_range[int(upper)]), bound(low_range[int(upper)])
    stay = PROB // 5
    state = [MASS] + [0] * (threshold - 1)
    future = flag_future(full_bins, threshold, high, low, stay, upper)
    onsets = []
    for onset in range(bins + 1):
        if onset + full_bins <= bins:
            onsets.append(grid(sum(x * y for x, y in zip(state, future)), MASS, upper))
        if onset < bins:
            state = null_step(state, low, high, stay, upper)
    return F(MASS - sum(state), MASS), min((F(v, MASS), i) for i, v in enumerate(onsets))


def mean_steps(threshold, up):
    down = F(4, 5) - up
    return threshold / (up - down) - down * (1 - (down / up) ** threshold) / (up - down) ** 2


def outward(value, digits, upper):
    scale = 10 ** digits
    integer = grid(value.numerator * scale, value.denominator, upper)
    return f"{integer // scale}.{integer % scale:0{digits}d}"


def run():
    false_high, (power_low, index) = all_onsets(26, False)
    false_low, (power_high, _) = all_onsets(26, True)
    assert 0 < false_low <= false_high < F(1, 20)
    assert 1 > power_high >= power_low > F(4, 5)
    print("Longest all-null watch: 2000 paid half-linewidth bins.")
    print("Rule: deterministic reflected-walk threshold 26.")
    print("Null probability of an alarm in envelope",
          f"[{outward(false_low,12,False)}, {outward(false_high,12,True)}]")
    print("Worst grid-aligned timely detection in envelope",
          f"[{outward(power_low,12,False)}, {outward(power_high,12,True)}]")
    print(f"Minimizing grid onset {index}, fully shifted bins 282")
    print("Continuous-time guard: pulse duration 141.5/D.")
    high, low = probabilities()
    for h in (26, 30):
        for name, rates in (("persistent signal", high), ("null", low)):
            lo, hi = mean_steps(h, rates[1]), mean_steps(h, rates[0])
            print(f"h={h}, {name}, mean attempts [{outward(lo,5,False)}, {outward(hi,5,True)}]",
                  f"mean exposure {float(lo/2):.5f}/D")


def comparison_checks():
    # Dimensionless time in units 1/D, with angular frequency increment A=D.
    d, length, alpha = 128, 141.5, .05
    placements = int(1000 // length)
    assert placements == 7
    ordinary_power = lambda dim: sin(min(pi/2, asin(sqrt(alpha/placements))
                                         + sqrt(length/(2*dim))))**2
    four_window_limit = 2*d*(asin(sqrt(.8))-asin(sqrt(alpha/4)))**2
    assert ordinary_power(d)<.543 and ordinary_power(1024)<.116
    assert four_window_limit>250
    print(f"Any committed delay: worst timely power at d=128 <= {ordinary_power(d):.8f}")
    print(f"Any committed delay: worst timely power at d=1024 <= {ordinary_power(1024):.8f}")
    print(f"Four disjoint windows require length >= {four_window_limit:.8f}")
    # Worst conditional mean delay for a synchronized, fixed-cadence alarm.
    W, gamma, t = 705, 67390, .5
    a = asin(sqrt(W/gamma))
    time_scale = d*(exp(2*t)-1)/t
    end = min(sqrt(W/time_scale),pi/2-a)
    survival_area = time_scale*(end**2/2 + end*sin(2*(a+end))/2
                                + (cos(2*(a+end))-cos(2*a))/4)
    assert survival_area>253
    print(f"Fixed rhythm: worst conditional ordinary mean delay >= {survival_area:.8f}")
    phi = NormalDist().cdf
    false = 28*phi(-3)
    timely = phi(sqrt(35/2)-3) - false
    print(f"Unwrapped phase, width 70: false <= {false:.8f}, timely >= {timely:.8f}")
    assert false<alpha and timely>.8438
    kl = lambda p,q: p*log(p/q)+(1-p)*log((1-p)/(1-q))
    print(f"Even a full phase record needs length >= {4*kl(.8,alpha/placements):.8f}")


def two_sided_check():
    def tail(up,down,upper):
        def quantize(value):
            return grid(value.numerator*PROB,value.denominator,upper)
        up,down=quantize(up),quantize(down)
        state=[MASS]
        for _ in range(380):
            next_state=[0]*(len(state)+2)
            for i,mass in enumerate(state):
                next_state[i]+=down*mass
                next_state[i+1]+=(PROB//5)*mass
                next_state[i+2]+=up*mass
            state=[grid(x,PROB,upper) for x in next_state]
        return F(sum(state[380+61:]),MASS)
    false=2*82*tail(F(2,5),F(2,5),True)
    high,low=probabilities(F(1,2))
    timely=tail(high[0],low[0],False)-false
    assert false<F(417,10000) and timely>F(8276,10000)
    print(f"Unknown sign, L=200/D: false <= {float(false):.8f}, timely >= {float(timely):.8f}")


if __name__ == "__main__":
    run()
    comparison_checks()
    two_sided_check()
