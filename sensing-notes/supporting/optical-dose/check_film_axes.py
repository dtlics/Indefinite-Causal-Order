"""Checks for forward Bell simulation of planar dichroic films (Python stdlib)."""
from cmath import exp
from math import cos, sin, pi, sqrt


def transpose(a):
    return [list(r) for r in zip(*a)]


def adj(a):
    return [[z.conjugate() for z in r] for r in transpose(a)]


def mul(a,b):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]


def plus(a,b):
    return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]


def times(a,w):
    return [[w*x for x in row] for row in a]


def inner(a,b):
    return sum(x.conjugate()*y for x,y in zip(a,b))


def norm(a):
    q = sqrt(inner(a,a).real)
    return [x/q for x in a]


def projected(v):
    return [[x*y.conjugate() for y in v] for x in v]


def action(a,v):
    return [sum(x*y for x,y in zip(row,v)) for row in a]


def block(a,b):
    return [r+[0,0] for r in a]+[[0,0]+r for r in b]


def rotate(x,angle):
    r = [[cos(angle),-sin(angle)],[sin(angle),cos(angle)]]
    return mul(mul(r,x),transpose(r))


def film(angle,eigen):
    return rotate([[eigen[0],0],[0,eigen[1]]],angle)


def path(c):
    return block(c,transpose(c))


def average(items):
    ans = [[0]*len(items[0][0]) for _ in items[0]]
    for item in items:
        ans = plus(ans,item)
    return times(ans,1/len(items))


def discrepancy(a,b):
    return max(abs(x-y) for r,s in zip(a,b) for x,y in zip(r,s))


def through(k,rho):
    return mul(mul(k,rho),adj(k))


PAULI = ([[1,0],[0,1]], [[0,1],[1,0]],
         [[0,-1j],[1j,0]], [[1,0],[0,-1]])


def check_covariance():
    a,b = (.93*exp(.2j),.61*exp(-.6j)),(.83*exp(-.33j),.78*exp(.65j))
    psi = norm([1,2j,.6-.3j,-.23])
    rho = projected(psi)
    leak = []
    for reflected in (False,True):
        ops = []
        for j in range(16):
            phi = j*pi/16
            for sign in ((1,-1) if reflected else (1,)):
                f = film(phi,a)
                g = film(phi+sign*.38,b)
                c = mul(g,f)
                assert discrepancy(transpose(c),mul(f,g)) < 2e-15
                ops.append(path(c))
        physical = average([through(k,rho) for k in ops])
        trials = []
        for p in PAULI:
            correction = block(p,p)
            encrypted = through(correction,rho)
            trials.append(through(correction,average([through(k,encrypted) for k in ops])))
        leak.append(discrepancy(physical,average(trials)))
        if reflected:
            assert max(discrepancy(physical,test) for test in trials) < 2e-14
            avg = average([mul(adj(k),k) for k in ops])
            assert max(abs(avg[i][j]-(avg[0][0] if i==j else 0)) for i in range(4)
                       for j in range(4)) < 2e-14
    assert leak[0] > .001
    print("Pauli teleportation error, signed frame then reflection-symmetric frame:",
          *(f"{x:.7g}" for x in leak))


def check_real_readout():
    # Real coefficient space, arbitrary complex input, four jointly measured outputs.
    psi = norm([.4j,.7+.4j,.9,-.3j])
    c = mul(film(.7,(.78,.43)),film(.17,(.94,.64)))
    coord = sum(c,[])
    g = [[[0.]*4 for _ in range(4)] for _ in range(4)]
    direct = [0.]*4
    for j in range(16):
        phi = j*pi/16
        images = []
        for idx in range(4):
            e = [[0.,0.],[0.,0.]]
            e[idx//2][idx%2] = 1.
            images.append(action(path(rotate(e,phi)),psi))
        result = action(path(rotate(c,phi)),psi)
        for y in range(4):
            direct[y] += abs(result[y])**2/16
            for i in range(4):
                for h in range(4):
                    g[y][i][h] += 2*(images[i][y].conjugate()*images[h][y]).real/16
    for i in range(4):
        for h in range(4):
            assert abs(sum(gy[i][h] for gy in g)-int(i==h)) < 2e-14
    using_bell = [inner(coord,action(gy,coord)).real/2 for gy in g]
    assert max(abs(a-b) for a,b in zip(using_bell,direct)) < 2e-14
    print("SO(2) real-film readout probabilities:",*[round(x,7) for x in direct])


def check_example():
    a,b=.75,.25
    u=a*a+b*b
    for angle in (0.,pi/4,pi/2):
        f,g=film(0,(1.,.5)),film(angle,(1.,.5))
        c,ct=mul(g,f),mul(f,g)
        s=sum(abs(x)**2 for row in c for x in row)/2
        dark=sum(abs(x-y)**2 for r,v in zip(c,ct) for x,y in zip(r,v))/8
        dot=cos(2*angle)
        assert abs(s-(u*u+4*a*a*b*b*dot)) < 1e-14
        assert abs(dark-b**4*(1-dot**2)) < 1e-14
        ident=PAULI[0]
        da=plus(ident,times(mul(adj(f),f),-1))
        db=plus(ident,times(mul(adj(g),g),-1))
        cross=plus(mul(adj(g),da),mul(db,f))
        mu=sum(cross[i][i] for i in range(2))/2
        assert abs(mu-(2*a*(1-u)-4*a*b*b*dot)) < 1e-14
        print(f"film angle {angle*180/pi:.0f} deg: survival {s:.8f}, "
              f"joint dark-and-survived {dark:.8f}, persistent loss visibility {mu/(1-s):.8f}")


if __name__=="__main__":
    check_covariance()
    check_real_readout()
    check_example()
