"""Check finite upper bounds for the spin-one switched channel using Python integers."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial, lcm


T = F(3, 10)
PI_LOW = F(3141592653589793, 10**15)
PI_HIGH = F(3141592653589794, 10**15)
LABELS = list(product(range(3), repeat=2))
LAST = 12


def atan_bounds(x):
    """Alternating series for the two positive reciprocals in Machin's formula."""
    high = sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(13))
    return high-x**27/27, high


def angular_drive(at_edge):
    """Enclose the sine-window integral at the center or at a ten-degree error."""
    a, b = atan_bounds(F(1, 5))
    c, d = atan_bounds(F(1, 239))
    assert PI_LOW < 16*a-4*d <= 16*b-4*c < PI_HIGH
    x, y = PI_LOW/18, PI_HIGH/18

    def series(z, shift, terms):
        return sum((-1)**k*z**(2*k)/factorial(2*k+shift) for k in range(terms))

    # sinc and cos are decreasing here. Even numbers of Taylor terms give lower bounds.
    low = F(6, 25)*series(y, 1, 6)
    high = F(6, 25)*series(x, 1, 7)
    if at_edge:
        low *= series(y, 0, 6)
        high *= series(x, 0, 7)
    den = 10**10
    return F(low*den//1, den), F(-((-high*den)//1), den)


def sector_weights(p, q):
    """Spin 0,1,2 weights of the normalized Choi vector for Z^p X^q."""
    # In the magnetic basis Y reverses the three levels with signs (+,-,+).
    # The matrix Y W^T Y replaces transposition in a real Cartesian spin basis.
    sign = (1, -1, 1)
    real_root = (F(1), F(-1, 2), F(-1, 2))
    swap_mean = sum(sign[k]*sign[(2-k-q) % 3]*real_root[(p*(2-2*k-q)) % 3]
                    for k in range(3))/3
    scalar = F(p == 0 and q == 0)
    return scalar, (1-swap_mean)/2, (1+swap_mean)/2-scalar


SECTOR = {label: sector_weights(*label) for label in LABELS}


def cell(drive):
    """Rational law conditional on at most twelve Poisson events in this cell."""
    forward, backward = (T+drive)/2, (T-drive)/2
    assert min(forward, backward) >= 0
    mass = defaultdict(F)
    for count in range(LAST+1):
        for f in range(count+1):
            b = count-f
            weight = forward**f * backward**b / (factorial(f)*factorial(b))
            if count:
                for clock in range(3):
                    mass[clock, (f-b) % 3] += weight/3
            else:
                mass[1, 0] += weight
    total = sum(mass.values())
    return {key: weight/total for key, weight in mass.items()}


def sector_program(left, right, biases):
    """Check a classical program that dominates all drives in the stated interval."""
    drive = (left+right)/2
    a = cell(drive)
    # Opposite drives exchange the two jump residues.
    b = {(m, n): a[m, (-n) % 3] for m, n in LABELS}
    probabilities = [F(0)]*3
    real = [F(0)]*3
    imag = [F(0)]*3
    for (m, n), (k, l) in product(LABELS, repeat=2):
        residue = (m*l-k*n) % 3
        for j, sector in enumerate(SECTOR[(m+k) % 3, (n+l) % 3]):
            mass = a[m, n]*b[k, l]*sector
            probabilities[j] += mass
            real[j] += mass*(F(1) if residue == 0 else F(-1, 2))
            # This stores the imaginary part divided by sqrt(3).
            imag[j] += mass*(F(0), F(1, 2), F(-1, 2))[residue]

    # Couple the same Poisson event times at fixed T. Each of the two cells
    # has expected sign mismatches at most |d-drive|/2. Conditioning away
    # events above LAST changes either cell by at most 2*T^(LAST+1)/(LAST+1)!.
    tail = 4*T**(LAST+1)/factorial(LAST+1)
    error = (right-left)/2 + tail
    assert imag[0] == 0 and real[0] == probabilities[0]
    for j in (1, 2):
        denominator = (probabilities[j]-error)**2 - (abs(real[j])+2*error)**2
        assert probabilities[j] > error and denominator > 0
        assert biases[j-1]**2 * denominator >= 3*(abs(imag[j])+error)**2
    # Sector probabilities themselves are independent of the opposite drive:
    # after both cells the no-jump term has clock 2. Conditional on jumps the
    # clock is uniform. The unconditioned sum of jump counts has zero bias.
    # We may therefore compute these two inequalities at this precise midpoint.
    assert probabilities[2]+tail <= F(556676, 10**6)
    assert probabilities[1]+probabilities[2]+tail <= F(981478, 10**6)


def classical_ceiling(bias, times):
    """Exact optimal classical decision from the two signed sector margins."""
    high = F(556676, 10**6)
    low = F(981478, 10**6)-high
    # The stronger program can discard a report or decrease its bias. Its
    # mass in the more informative sector and its total reporting mass both
    # dominate the physical ones, as checked above.
    assert 0 <= bias[0] <= bias[1] <= 1
    prob = [(0, 0, 1-low-high)]
    for du, dv, mass, contrast in [(1,0,low,bias[0]), (0,1,high,bias[1])]:
        prob.extend([(du,dv,mass*(1+contrast)/2), (-du,-dv,mass*(1-contrast)/2)])
    denominator = lcm(*(v.denominator for _, _, v in prob))
    moves = [(u,v,int(w*denominator)) for u,v,w in prob]
    assert sum(w for _,_,w in moves) == denominator
    counts = {(0,0): 1}
    result = {}
    for n in range(1, max(times)+1):
        step = defaultdict(int)
        for (u,v), count in counts.items():
            for du,dv,w in moves:
                step[u+du,v+dv] += w*count
        counts = step
        if n in times:
            # The opposite hypothesis reverses both signs. Taking the larger
            # likelihood is exact, including ties, under equal prior odds.
            numerator = sum(max(c, counts[-u,-v]) for (u,v),c in counts.items())
            result[n] = F(numerator, 2*denominator**n)
    return result


def main():
    low = angular_drive(True)
    peak = angular_drive(False)
    assert 0 < low[0] < low[1] < peak[0] < peak[1] < T
    for name, bounds, rates, subdivisions, ceilings in (
        ("phase centered", peak, (174997,240940), 1, (F(".896057"),F(".945262"))),
        ("ten-degree error", low, (172448,237372), 1, (F(".892584"),F(".942532"))),
        ("any error through ten degrees", (low[0],peak[1]), (175500,241500), 32,
         (F(".898"),F(".947"))),
    ):
        bias = tuple(F(v,10**6) for v in rates)
        a,b = bounds
        for i in range(subdivisions):
            sector_program(a+(b-a)*i/subdivisions, a+(b-a)*(i+1)/subdivisions, bias)
        ans = classical_ceiling(bias, (34,55))
        assert ans[34] < ceilings[0] and ans[55] < ceilings[1]
        displayed = [-((-ans[n]*10**9)//1) for n in (34,55)]
        print(f"{name}: P(34) <= 0.{displayed[0]:09d}, P(55) <= 0.{displayed[1]:09d}")


if __name__ == '__main__':
    main()
