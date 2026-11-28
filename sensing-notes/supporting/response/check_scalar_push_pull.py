"""Checks for the scalar push-pull search packet. Python 3, standard library.

Enumerates all time-ordered words and their interference coefficients, then
independently averages a chronological receiver over every mask on two pixels.
"""

from cmath import exp
from itertools import combinations, combinations_with_replacement, product
from math import asin, ceil, comb, cos, isclose, log, log1p, pi, sin, sqrt


def word_info(word, m):
    # Coordinates: X_0,...,X_{m-1},Y_0,...,Y_{m-1}, common piston Z.
    charge = [0]*(2*m + 1)
    signal = [0]*m
    exposed = set()
    for site, time, j, pol in word:
        if not pol:
            continue
        exposed.add(j)
        if time == 0:
            charge[j + (m if site == "B" else 0)] += pol
        else:
            charge[j + (m if site == "A" else 0)] -= pol
            charge[-1] += pol
            signal[j] += pol*(1 if site == "B" else -1)
    return tuple(charge), tuple(signal), exposed


def charge_label(charge, local_order):
    return tuple(x % local_order for x in charge[:-1]) + (charge[-1] % 3,)


def drive_power(signal, mark):
    return sum(signal) - (2*signal[mark] if mark is not None else 0)


def enumerate_sectors(m, local_order, sites):
    sectors = {}
    for t, u in combinations_with_replacement((0, 1), 2):
        for i, j, a, b in product(range(m), range(m), (-1, 0, 1), (-1, 0, 1)):
            # Multiple bypass schedules can be coherent. Their identical words
            # are kept here so cross-pairs involving them are tested as well.
            word = ((sites[0], t, i, a), (sites[1], u, j, b))
            charge, signal, exposed = word_info(word, m)
            key = charge_label(charge, local_order)
            sectors.setdefault(key, []).append((signal, exposed, word))
    drive = 0.61
    q = sin(drive)**2
    coherent_count = 0
    for key, rows in sectors.items():
        addresses = {j % m for j, x in enumerate(key[:-1]) if x}
        if addresses:
            assert len(addresses) <= 2
            assert all(exposed == addresses for _, exposed, _ in rows)
            for signal, _, _ in rows:
                for mark in set(range(m)) - addresses:
                    assert drive_power(signal, mark) == drive_power(signal, None)
            continue
        if key[-1] == 0:
            assert all(not exposed for _, exposed, _ in rows)
            continue
        coherent_count += 1
        for sa, exposed_a, wa in rows:
            assert len(exposed_a) == 1 and (wa[0][1], wa[1][1]) == (0, 1)
            for sb, exposed_b, wb in rows:
                assert wb[1][3] == wa[1][3]
                for mark in range(m):
                    phase = drive_power(sa, mark) - drive_power(sb, mark)
                    same = (mark in exposed_a) == (mark in exposed_b)
                    expected = (1-q) + q*(1 if same else -1)
                    assert isclose(cos(drive*phase), expected, abs_tol=2e-15)
        if local_order == 3:
            assert all(w[0][3] == w[1][3] for _, _, w in rows)
    assert coherent_count == 2
    return len(sectors)


def path_terms(m, sites, local_order):
    # Each register is (address, polarity choice). A Fourier gate across this
    # whole register changes the address and recombines old polarity branches.
    # Keep a further two-level memory correlated with the first register.
    n = 3*m
    pol = (1, -1, 0)
    terms = []
    for start, finish in product(range(n), repeat=2):
        i, a = divmod(start, 3)
        j, b = divmod(finish, 3)
        word = ((sites[0], 0, i, pol[a]), (sites[1], 1, j, pol[b]))
        charge, signal, _ = word_info(word, m)
        known = exp(2j*pi*start*finish/n)/n
        output = 2*finish + start % 2
        terms.append((output, known, charge, signal, charge_label(charge, local_order)))
    return terms, 2*n


def physical_memory_check(local_order, sites):
    m, drive = 2, 0.61
    terms, size = path_terms(m, sites, local_order)
    local_roots = [exp(2j*pi*x/local_order) for x in range(local_order)]
    piston_roots = [exp(2j*pi*x/3) for x in range(3)]
    trials = local_order**(2*m)*3*2
    for mark in (None, 0, 1):
        exact = [[0j]*size for _ in range(size)]
        physical = [[0j]*size for _ in range(size)]
        for a, coeff_a, _, sa, key_a in terms:
            for b, coeff_b, _, sb, key_b in terms:
                if key_a == key_b:
                    delta = drive_power(sa, mark)-drive_power(sb, mark)
                    exact[a][b] += coeff_a*coeff_b.conjugate()*cos(drive*delta)
        for masks in product(range(local_order), repeat=2*m):
            for piston, sign in product(range(3), (-1, 1)):
                output = [0j]*size
                for a, coeff, charge, signal, _ in terms:
                    local = sum(k*x for k, x in zip(charge[:-1], masks))
                    factor = local_roots[local % local_order]*piston_roots[(charge[-1]*piston) % 3]
                    output[a] += coeff*factor*exp(1j*sign*drive*drive_power(signal, mark))
                for a in range(size):
                    for b in range(size):
                        physical[a][b] += output[a]*output[b].conjugate()/trials
        assert abs(sum(exact[a][a] for a in range(size))-1) < 1e-12
        assert max(abs(physical[a][b]-exact[a][b])
                   for a, b in product(range(size), repeat=2)) < 2e-12


def check_piston():
    drive = 0.61
    # In one definite site order, two forward visits and two inverse visits
    # give Z H_j and conjugate(Z H_j). A known piston therefore flags the mark.
    for local_et, piston, response in product(range(3), (1, -1), (1, -1)):
        x = exp(2j*pi*local_et/3)
        h = exp(1j*drive*response)
        a, b = x, piston*h/x
        forward, reverse = b*a, b.conjugate()*a.conjugate()
        assert abs((forward+reverse)/2 - piston*cos(drive)) < 1e-14
        assert abs((forward-reverse)/2 - 1j*piston*response*sin(drive)) < 1e-14
    assert abs(sum(exp(4j*pi*c/3) for c in range(3))/3) < 1e-14


def check_short_random_seed():
    # Eight pixel settings from a random cubic polynomial over GF(8); output
    # the low bit. Verify that every character involving 1--4 settings vanishes.
    def multiply(a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            a <<= 1
            if a & 8:
                a ^= 0b1011  # x^3 + x + 1
            b >>= 1
        return result

    masks = []
    for address in range(8):
        row, power = 0, 1
        for j in range(4):
            for bit in range(3):
                if multiply(1 << bit, power) & 1:
                    row |= 1 << (3*j+bit)
            power = multiply(power, address)
        masks.append(row)
    for k in range(1, 5):
        for rows in combinations(masks, k):
            parity = 0
            for row in rows:
                parity ^= row
            assert parity  # At least one uniform seed bit changes this sign product.


def search_counts():
    term = bessel = 1.0
    for j in range(1, 30):
        term *= -(0.7/j)**2
        bessel += term
    q = (1-bessel)/2
    repeats = ceil(log(1-sqrt(0.95))/log1p(-q))
    achieved = (1-(1-q)**repeats)**2
    assert repeats == 16 and achieved > 0.96
    print(f"ordinary pair scans: q={q:.9f}, {repeats} repetitions per comparison, "
          f"success at least {achieved:.9f}")
    for m in (1024, 4096):
        print(f"  {m} locations: at most {(m//2 + 1)*repeats} packets")
    for m, marks, attempts, expected in ((1024,25,45,.95606356),(4096,50,86,.96149967)):
        tail = sum(comb(attempts,k)*2**k for k in range(marks,attempts+1))/3**attempts
        success = tail*sin((2*marks+1)*asin(1/sqrt(m)))**2
        assert abs(success-expected) < 1e-8
        print(f"  fair-sign drive with q=2/3: {attempts} attempts at M={m}, success {success:.9f}")


if __name__ == "__main__":
    for order in (2, 3):
        for sites in ("AB", "BA"):
            sectors = enumerate_sectors(3, order, sites)
            physical_memory_check(order, sites)
            print(f"{order} local phase levels, order {sites}: {sectors} charge sectors, "
                  "full coherent memory and mask average agree")
    check_piston()
    print("a fixed or binary piston permits the heralded gate in definite order")
    check_short_random_seed()
    print("four-wise independent binary mask example verified on eight settings")
    search_counts()
