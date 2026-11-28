"""Reproduce the finite image counts. Only the Python standard library is needed."""

from decimal import Decimal, ROUND_CEILING, localcontext
from fractions import Fraction
from math import comb


def binary_entropy(x):
    if x == 0 or x == 1:
        return Decimal(0)
    return -x*x.ln() - (1-x)*(1-x).ln()


def program_excitation(d):
    d = Decimal(d)
    scale = (1-2/(d*(d-2)))**-2 + (2/((d-2)**2-2))**2
    return (1-1/scale.sqrt())/2


def parity_divergence(r, q, contrast):
    total = Decimal(0)
    for j in range(r//2+1):
        p = q**j*(1-q)**(r-j)
        s = q**(r-j)*(1-q)**j
        t = s/(p+s)
        v = (1-contrast**2)*t*(1-t)
        small = 2*v/(1+(1-4*v).sqrt())
        pairs = comb(r,j) if 2*j<r else comb(r,j)//2
        total += pairs*(p+s)*(binary_entropy(t)-binary_entropy(small))
    return total


def open_faces(side):
    horizontal_count = side*(side+1)
    def horizontal(row, col):
        return 1 << (row*side+col)
    def vertical(row, col):
        return 1 << (horizontal_count+row*(side+1)+col)
    return [horizontal(row,col) | horizontal(row+1,col)
            | vertical(row,col) | vertical(row,col+1)
            for row in range(side) for col in range(side)]


def binary_rank(rows):
    pivots = {}
    for row in rows:
        residue = row
        while residue:
            index = residue.bit_length()-1
            if index not in pivots:
                pivots[index] = residue
                break
            residue ^= pivots[index]
    return len(pivots)


def check_odd_test():
    for d in (4,16,64,256):
        b = 1/(1+Decimal(d)**2)
        a = 1-b
        s = 1-1/(a/b).ln()
        coefficient = a*b*(a**s-b**s)*(a**(1-s)-b**(1-s))/(a-b)**2
        floor = b*(1-(-Decimal(1)).exp())**2
        assert coefficient >= floor
        for contrast in (Decimal('0.000001'),Decimal('0.25'),Decimal('0.9'),Decimal(1)):
            radius = ((a-b)**2 + 4*contrast**2*a*b).sqrt()
            high = (1+radius)/2
            low = 2*(1-contrast**2)*a*b/(1+radius)
            mixing = (1-(a-b)/radius)/2
            q_s = ((high**s*(1-mixing)+low**s*mixing)*a**(1-s)
                   + (high**s*mixing+low**s*(1-mixing))*b**(1-s))
            assert 1-q_s + Decimal('1e-56') >= contrast**2*coefficient


def switch_success(images, candidates, effective_bias):
    """Exact tie-broken maximum likelihood, using a single integer denominator."""
    p = (1+effective_bias)/2
    yes, den = p.numerator, p.denominator
    below, numerator = 0, 0
    for k in range(images+1):
        null_mass = comb(images,k)
        numerator_for_tie = (below+null_mass)**candidates-below**candidates
        assert numerator_for_tie % null_mass == 0
        active_mass = comb(images,k)*yes**k*(den-yes)**(images-k)
        numerator += active_mass*(numerator_for_tie//null_mass)
        below += null_mass
    return Fraction(numerator, candidates*2**(images*(candidates-1))*den**images)


def main():
    faces = open_faces(8)
    assert len(faces) == binary_rank(faces) == 64
    assert max(map(int.bit_length, faces)) == 144
    bias = Fraction(1,2)*Fraction(9,10)**4
    low, high = (switch_success(n, len(faces), bias) for n in (71,72))
    assert low < Fraction(2,3) < high
    print(f'Switched success: 71 = {float(low):.12f}; 72 = {float(high):.12f}')
    with localcontext() as ctx:
        ctx.prec = 65
        check_odd_test()
        m, lam, err = Decimal(64), Decimal(1)/2, Decimal(1)/3
        required_info = m.ln()-binary_entropy(err)-err*(m-1).ln()
        for d,expected in ((16,130401),(64,43373265)):
            q = program_excitation(d)
            div = parity_divergence(4,q,lam)
            upper = div-m*parity_divergence(4,q,lam/m)
            required = int((required_info/upper).to_integral_value(rounding=ROUND_CEILING))
            assert required == expected
            print(f'd={d}: D4={div:.14g}, Holevo upper={upper:.14g}, ordinary >= {required}')
            # Every entropy block remains finite through the hard-constraint endpoint.
            for r in (1,2,3,4,5):
                assert 0 < parity_divergence(r,q,lam) < parity_divergence(r,q,Decimal(1))
    assert 72*144 == 10368 and 130401*144 == 18777744


if __name__ == '__main__':
    main()
