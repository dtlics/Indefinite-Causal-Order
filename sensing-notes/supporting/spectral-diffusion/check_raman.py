"""One photon and two finite, independent acoustic oscillators. Standard-library audit."""
from collections import defaultdict
import cmath
import math


def coherent(mean, cutoff=37):
    coordinates = [math.exp(-mean / 2)]
    for n in range(1, cutoff):
        coordinates.append(coordinates[-1] * math.sqrt(mean / n))
    assert abs(sum(c*c for c in coordinates) - 1) < 1e-12
    return coordinates


def cell(state, which, sign, angle, pulse):
    """Stokes/anti-Stokes evolution in each fixed-energy two-dimensional sector."""
    result = defaultdict(complex)
    for (sideband, n_a, n_b), amplitude in state.items():
        n = (n_a, n_b)[which]
        coupling = pulse * math.sqrt(n if sideband else n + 1)
        phase = cmath.exp(1j * angle * sign * sideband)
        result[sideband, n_a, n_b] += amplitude * phase * math.cos(coupling)
        if not sideband or n:
            new_na, new_nb = n_a, n_b
            change = -1 if sideband else 1
            if which == 0:
                new_na += change
            else:
                new_nb += change
            result[1 - sideband, new_na, new_nb] -= 1j * amplitude * phase * math.sin(coupling)
    return result


def branches(beta, pulse, angle):
    initial = {(0, n, m): a*b for n, a in enumerate(beta)
               for m, b in enumerate(beta) if a*b != 0}
    overlaps = {1: 0j, -1: 0j}
    for x in (-1, 1):
        for y in (-1, 1):
            ab = cell(cell(initial, 0, x, angle, pulse), 1, y, angle, pulse)
            ba = cell(cell(initial, 1, y, angle, pulse), 0, x, angle, pulse)
            value = sum(ba.get(label, 0j).conjugate() * amp for label, amp in ab.items())
            overlaps[x*y] += value / 2
    mean = (overlaps[1].real + overlaps[-1].real) / 2
    slope = (overlaps[1].real - overlaps[-1].real) / 2
    return mean, slope, slope**2 / (1 - mean**2)


def closed(beta, pulse):
    """Order-independent and parity-sensitive overlaps at angle pi/2."""
    beta = list(beta) + [0.0]
    elastic_carrier, elastic_side, stokes, anti = [], [], [], []
    for n in range(len(beta)):
        elastic_carrier.append(beta[n] * math.cos(pulse * math.sqrt(n+1)))
        elastic_side.append(beta[n] * math.cos(pulse * math.sqrt(n)))
        stokes.append(beta[n-1] * math.sin(pulse * math.sqrt(n)) if n else 0)
        anti.append(beta[n+1] * math.sin(pulse * math.sqrt(n+1)) if n+1 < len(beta) else 0)
    def dot(u, v):
        return sum(x*y for x,y in zip(u,v,strict=True))
    offset = dot(elastic_carrier, elastic_carrier)**2 + dot(elastic_carrier, stokes)**2
    slope = dot(stokes, anti)**2 + dot(stokes, elastic_side)**2
    known_contrast_sq = dot(beta, elastic_side)**2 + dot(beta, anti)**2
    conversion = dot(stokes, stokes)
    return offset, slope, slope**2 / (1-offset**2), known_contrast_sq**2, conversion


def main():
    from math import pi
    for beta, label, pulse in [(coherent(4), "coherent mean 4", .659),
                               (coherent(2), "coherent mean 2", .771),
                               ([1.0], "separate vacuum", .659),
                               ([0.0,1.0], "separate one-phonon Fock states", .659)]:
        direct = branches(beta, pulse, pi/2)
        compact = closed(beta, pulse)
        assert all(abs(x-y) < 1e-10 for x,y in zip(direct,compact[:3],strict=True))
        offset, slope, info, known, conversion = compact
        print(f"{label}: conversion={conversion:.7f}, X0={offset:.7f}, slope={slope:.7f}, "
              f"switch F={info:.7f}, d=64 ordered upper=0.125, known-j fixed F>={known:.7f}")
        if label == "coherent mean 4":
            no_phase = branches(beta, pulse, 0)[0]
            cross = (no_phase - offset - slope)/2
            mean = offset + 2*cross*math.exp(-.5) + slope*math.exp(-1)
            gaussian_info = (slope*math.exp(-1))**2 / (1-mean**2)
            eta, visibility = .7, .9
            lossy_info = eta*(visibility*slope)**2 / (1-(visibility*offset)**2)
            print(f"Gaussian x,y at angle=1 radian: cross={cross:.7f}, F={gaussian_info:.7f}; "
                  f"lossy binary F={lossy_info:.7f}, matched bound={4*(1+eta)/64:.7f}")


if __name__ == "__main__":
    main()
