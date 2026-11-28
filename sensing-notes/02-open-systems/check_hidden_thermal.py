"""Exact algebra checks for thermal contacts sharing a hidden axis (Python 3)."""
from fractions import Fraction as F
from itertools import permutations


def matrix(n, fn):
    return [[fn(i,j) for j in range(n)] for i in range(n)]


def perm(wires, i):
    bits = [(i >> k) & 1 for k in reversed(range(len(wires)))]
    return sum(bits[w] << (len(wires)-1-k) for k,w in enumerate(wires))


def mul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def positive(a):
    """Positive-semidefinite LDL with rational pivots (including null space)."""
    a = [[F(x) for x in row] for row in a]
    assert all(a[i][j] == a[j][i] for i in range(len(a)) for j in range(i))
    while a:
        d = a[0][0]
        assert d >= 0
        if d == 0:
            assert all(x == 0 for x in a[0])
            a = [row[1:] for row in a[1:]]
        else:
            a = matrix(len(a)-1,lambda i,j:a[i+1][j+1]-a[i+1][0]*a[0][j+1]/d)


def ordered_tester():
    # Input legs converted from conjugate spin by iY; all legs are spins 1/2.
    trip = matrix(8,lambda i,j:F(int(i==j)+int(perm((1,0,2),i)==j),2))
    sym = matrix(8,lambda i,j:F(sum(perm(w,i)==j for w in permutations(range(3))),6))
    s = matrix(8,lambda i,j:(int(i==j)-trip[i][j])/4+
               (trip[i][j]-sym[i][j])/2+sym[i][j]/8)
    # Use Fraction to retain exact division on each entry.
    positive(s)
    for i in range(4):
        for j in range(4):
            assert s[2*i][2*j]+s[2*i+1][2*j+1] == F(int(i==j),2)
    sing = {3:2,12:2,5:-1,6:-1,9:-1,10:-1}
    p0 = matrix(16,lambda i,j:F(sing.get(i,0)*sing.get(j,0),12))
    both = matrix(16,lambda i,j:F(sum(perm(w,i)==j for w in
                 [(0,1,2,3),(1,0,2,3),(0,1,3,2),(1,0,3,2)]),4))
    anti = matrix(16,lambda i,j:F(int(i==j)-int(perm((2,3,0,1),i)==j),2))
    p1 = mul(both,anti)
    effect = matrix(16,lambda i,j:p0[i][j]/2+p1[i][j]/4)
    positive(effect)
    positive(matrix(16,lambda i,j:s[i//2][j//2]*(i%2==j%2)-effect[i][j]))
    return effect


def check(s,r):
    g=1-s*s
    h=(1-s)**2/4
    total=g-g*g/4
    minus=g*h+g*g*(1-r)/8
    expected=[minus,total-minus,1-total]
    if s>=F(1,3):
        first=g/2+h
        returned=h*h+g*g*(1-r)/8
        delta=g*h-h*h
        assert total-first-delta == g*(12*s-s*s-3)/16 >= 0
        pieces=[delta,total-first-delta,1-total]
        assert min(pieces)>=0 and sum(pieces)==1-first
        actual=[returned+pieces[0],first-returned+pieces[1],pieces[2]]
    else:
        ps=(1-g*g*r)/4
        k=g*h+g*g/8-F(1,8)
        assert min(k,total-k-F(1,2),1-total)>=0
        actual=[k+ps/2,total-k-ps/2,1-total]
    assert actual==expected
    v=g*g/8
    f_switch=v*v*(1/minus+1/(total-minus))
    event=2*h*h/3+g*h/2+7*g*g*(1-r)/48
    f_ord=(7*g*g/48)**2/(event*(1-event))
    assert f_ord >= F(7,6)*f_switch
    return f_switch,f_ord


def poly(coeff, x):
    return sum(c*x**k for k,c in enumerate(coeff))


def uniform_sign():
    # At the worst endpoint r=0, 7 p_s(1-p_s/S)-6 p_d(1-p_d)
    # = x^3 P(x) / [3(1+x)^8(1+x+x^2)], x=(1-s)/(1+s).
    # In its Bernstein expansion the numerator stays positive on 0<=x<=1.
    from math import comb
    coeff=[27,158,188,10,-157,-128,-40,-4]
    # Substitute x=y/(1+y) and clear (1+y)^7.
    transformed=[sum(coeff[i]*comb(7-i,k-i) for i in range(k+1)) for k in range(8)]
    assert transformed==[27,347,1703,4265,5868,4278,1350,54]
    for x in [F(i,8) for i in range(1,9)]:
        g=4*x/(1+x)**2
        total=g-g*g/4
        ps=g*g*(2*x+1)/8
        pd=g*g*(2*x*x+6*x+7)/48
        lhs=7*ps*(1-ps/total)-6*pd*(1-pd)
        assert lhs==x**3*poly(coeff,x)/(3*(1+x)**8*(1+x+x*x))


if __name__=='__main__':
    ordered_tester()
    uniform_sign()
    for s in [F(i,24) for i in range(0,24)]:
        for r in [F(i,10) for i in range(11)]:
            check(s,r)
    sw,achieved=check(F(1,2),F(1,4))
    print('Exact tester positivity, universal sign and 264 simulator comparisons passed.')
    print('g=3/4, r=1/4: raw switch',sw,'ordered binary test',achieved)
