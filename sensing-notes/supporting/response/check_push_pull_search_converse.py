"""Charge-sector classification, mean channels, progress inequality, and finite searches."""

from collections import defaultdict
from itertools import product
from math import asin, ceil, cos, pi, sin, sqrt


def addresses_in_sectors(modes, order):
    options = [None] + list(product("EL", range(modes), (-1, 1)))
    groups = defaultdict(list)
    for left, right in product(options, repeat=2):
        if left and right and left[0] == "L" and right[0] == "E":
            continue
        charges = [0]*(2*modes)
        z_charge = 0
        visits = [(port, choice) for port, choice in zip(order, (left,right)) if choice]
        for site, (clock, j, polarity) in visits:
            # AE and BL contain X_j. BE and AL contain Y_j.
            is_x = (site=="A") == (clock=="E")
            charges[(0 if is_x else modes)+j] += polarity if clock=="E" else -polarity
            if clock=="L":
                z_charge += polarity
        groups[tuple(charges), z_charge].append(visits)
    for (charges,z_charge), words in groups.items():
        occupied = {entry[1] for word in words for _,entry in word}
        if any(charges):
            support = {i % modes for i,coeff in enumerate(charges) if coeff}
            assert occupied == support and len(support) <= 2
        elif z_charge:
            assert len(words) == modes
            for word in words:
                early, late = [label for _,label in word]
                assert early[0]=="E" and late[0]=="L"
                assert early[1:]==late[1:] and z_charge==late[2]
        else:
            assert words == [[]]
        for word in words:
            first_late=[j for port,(clock,j,_) in word if port==order[0] and clock=="L"]
            for j in first_late:
                assert any(charges) and (charges[j] or charges[modes+j])
    return len(groups)


def mul(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*b)) for row in a)


def dag(a):
    return tuple(tuple(v.conjugate() for v in col) for col in zip(*a))


def trace(a):
    return sum(row[i] for i,row in enumerate(a))


def times(a,t):
    return tuple(tuple(x*t for x in row) for row in a)


def add(a,b):
    return tuple(tuple(x+y for x,y in zip(row,col)) for row,col in zip(a,b))


def check_free_modes():
    eye=((1,0),(0,1))
    pauli=(eye, ((0,1),(1,0)), ((0,-1j),(1j,0)), ((1,0),(0,-1)))
    axes=[times(p,t) for p in pauli[1:] for t in (1,-1)]
    # Test individual interaddress CP cross blocks; positive and negative polarisations.
    # Arbitrary interstage matrix entries represent memory input-output blocks.
    ka=((.17+.1j,-.31j),(.35,-.41)); kb=((.29,.25j),(.3-.13j,-.11))
    x=((.3j,.6),(.2-.4j,.5))
    angle=.71
    for direction in (1,-1):
        for sa,sb in product((1,-1),repeat=2):
            actual=times(eye,0); base=times(eye,0)
            for z,g in product(pauli,axes):
                def mean(s,k):
                    h=add(times(eye,cos(angle)), times(g,1j*s*sin(angle)))
                    if direction==1:
                        return times(mul(z,h),trace(k)/2)
                    return times(eye,trace(mul(dag(mul(z,h)),k))/2)
                actual=add(actual,mul(mul(mean(sa,ka),x),dag(mean(sb,kb))))
                base=add(base,mul(mul(mean(1,ka),x),dag(mean(1,kb))))
            scalar=cos(angle)**2+sa*sb*sin(angle)**2
            assert max(abs(actual[i][j]-scalar*base[i][j])
                       for i,j in product(range(2),repeat=2)) < 2e-13
    for k in (ka,kb):
        mean=times(eye,0)
        for x_p in pauli:
            mean=add(mean,times(mul(mul(dag(x_p),k),x_p),.25))
        assert max(abs(mean[i][j]-(trace(k)/2 if i==j else 0))
                   for i,j in product(range(2),repeat=2))<1e-12
    for sign in (1,-1):
        for a,b,i,j in product(range(2),repeat=4):
            gram=0j
            for z,g in product(pauli,axes):
                h0=add(times(eye,cos(angle)),times(g,1j*sin(angle)))
                hs=add(times(eye,cos(angle)),times(g,1j*sign*sin(angle)))
                gram+=mul(z,h0)[a][b].conjugate()*mul(z,hs)[i][j]
            gram/=len(pauli)*len(axes)
            overlap=1 if sign==1 else cos(2*angle)
            assert abs(gram-(a==i)*(b==j)*overlap/2)<1e-12


def j0(x):
    term=total=1
    for k in range(1,40):
        term*=-(x/(2*k))**2
        total+=term
    return total


def bin_less(n,p,k):
    term=total=(1-p)**n
    for i in range(1,k):
        term*=((n-i+1)/i)*p/(1-p)
        total+=term
    return total


if __name__=="__main__":
    for direction in ("AB","BA"):
        print(direction, "three-address charge sectors", addresses_in_sectors(3,direction))
    check_free_modes()
    q=(1-j0(1.4))/2
    for factor, bound in ((1,1), (2*q,q/(1-q))):
        for a,b in product((0, .3, -.7j, 1+.2j),repeat=2):
            progress=abs(a-(1-factor)*b)**2-abs(a-b)**2
            assert progress<=bound*abs(a)**2+1e-13
    for M, queries, shots in [(1024,25,157),(4096,50,289)]:
        ideal=sin((2*queries+1)*asin(1/sqrt(M)))**2
        timeout=bin_less(shots,q,queries)
        success=ideal*(1-timeout)
        lower=ceil(M*(sqrt(1-1/M)-sqrt(.05))**2/max(2,q/(1-q)))
        interleaved=ceil(M*(sqrt(1-1/M)-sqrt(.05))**2/(1+max(2,q/(1-q))))
        print(f"M={M}, query gate p={q:.10f}, {queries} marks in {shots} packets; "
              f"Pcorrect>={success:.8f}, completed/interleaved floors {lower}/{interleaved}")
        assert success>.97 and lower>interleaved>shots
