"""Stationary charge-flow reconstruction and equilibrium exchange checks.

Python 3 standard library. Rates are reported fits in inverse milliseconds.
"""
from cmath import exp as phase
from itertools import product
from math import ceil, comb, exp, log, pi, sqrt
from fractions import Fraction as F

def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def transition(generator,tau):
    # Uniformization of a three-state continuous-time chain. At 0.2 ms
    # the residual Poisson tail after 72 terms is below 1e-100.
    n=len(generator)
    rate=max(-generator[i][i] for i in range(n))
    ident=[[float(i==j) for j in range(n)] for i in range(n)]
    step=[[ident[i][j]+generator[i][j]/rate for j in range(n)] for i in range(n)]
    power=ident
    result=[[0.]*n for _ in range(n)]
    w=exp(-rate*tau)
    for k in range(72):
        result=[[result[i][j]+w*power[i][j] for j in range(n)] for i in range(n)]
        power=mm(power,step)
        w*=rate*tau/(k+1)
    assert w/(1-rate*tau/73)<1e-100
    return result

def chirp(weights,marks,u):
    return sum(weights[i][j]*phase(1j*u*(marks[j]-marks[i]))
               for i,j in product(range(len(marks)),repeat=2))

def majority(n,p):
    return sum(comb(n,k)*p**k*(1-p)**(n-k) for k in range(n//2+1,n+1))

def check_flow():
    # Rows are starting states L, R, D (double occupation).
    rate=[[-2.8,1.8,1.0],[1.7,-5.7,4.0],[1.5,.3,-1.8]]
    stationary=[F(151,425),F(59,425),F(215,425)]
    pop=list(map(float,stationary))
    assert max(abs(x) for x in mm([pop],rate)[0])<1e-14
    tau=.2
    p=transition(rate,tau)
    w=[[pop[i]*p[i][j] for j in range(3)] for i in range(3)]
    marks=[0,1,5]
    cf=[chirp(w,marks,2*pi*u/7) for u in range(7)]
    recovered=[sum(cf[u]*phase(-2j*pi*k*u/7) for u in range(7)).real/7
               for k in range(7)]
    bins=[(marks[j]-marks[i])%7 for i,j in product(range(3),repeat=2) if i!=j]
    assert sorted(bins)==list(range(1,7))
    assert max(abs(recovered[(marks[j]-marks[i])%7]-w[i][j]) for i,j in
               product(range(3),repeat=2) if i!=j)<1e-13
    strength=.9
    chi=chirp(w,marks,2*pi/3)
    readout=(1+strength*chi.imag)/2
    n=next(n for n in range(1,1000,2) if majority(n,readout)>=.95)
    overlap=sum(sqrt(w[i][j]*w[j][i]) for i,j in product(range(3),repeat=2))
    direct_n=ceil(log(.1)/log(overlap))
    assert direct_n==188 and overlap**direct_n/2<.05
    visible_fraction=.10
    flagged_overlap=1-visible_fraction*(1-overlap)
    ordinary_n=ceil(log(1-.9**2)/(2*log(flagged_overlap)))
    assert ordinary_n==682>n
    edge=[(0,1),(1,2),(2,0)]
    current=[pop[i]*rate[i][j]-pop[j]*rate[j][i] for i,j in edge]
    ep=sum((w[i][j]-w[j][i])*log(w[i][j]/w[j][i]) for i,j in edge)/tau
    true_ep=sum((pop[i]*rate[i][j]-pop[j]*rate[j][i])*
                log(pop[i]*rate[i][j]/(pop[j]*rate[j][i])) for i,j in edge)
    assert max(current)-min(current)<1e-14 and 0<ep<true_ep
    shots=ceil(24*log(12/.05)/(49*strength**2*.02**2))
    print("Finite-lag forward flows W (rows L,R,D)",w)
    print(f"Stationary bond current {current[0]:.9f}/ms. Endpoint entropy bound {ep:.9f}, path value {true_ep:.9f} kB/ms")
    print(f"Clock characteristic {chi.real:.9f} + i {chi.imag:.9f}; noisy sign vote p={readout:.9f}")
    print(f"95 percent majority: {n} specimens, p={majority(n,readout):.9f}; previous odd size p={majority(n-2,readout):.9f}")
    print(f"Direct endpoints: overlap {overlap:.9f}, at most {direct_n} pairs suffice for 95 percent")
    print(f"Flagged ideal endpoints on 10 percent of fresh specimens: at least {ordinary_n} attempted pairs for 95 percent")
    print(f"All six flows within .02 with simultaneous probability .95: {shots} reads per quadrature, {6*shots} total")

def check_calorimeter():
    p,g=F(1,4),F(2,5)
    s=2*p*(1-p)
    move=s*g
    fisher=s/(g*(1-s*g))
    assert move==F(3,20) and fisher==F(75,68)
    # Both initial endpoint occupations reveal whether the pair could exchange.
    assert s/(g*(1-g))>fisher
    print("Thermal example: a heat quantum changes side with probability",move,"F_g",fisher)

def check_tags():
    for prime in (3,5,7,11,13):
        mark=[2*prime*i+(i*i%prime) for i in range(prime)]
        diffs={b-a for a in mark for b in mark if a!=b}
        assert len(diffs)==prime*(prime-1)
    for p in (.1,.3,.8):
        z=p*1j+(1-p)*(-1j)
        assert abs((1+z.imag)/2-p)<1e-15

if __name__=="__main__":
    check_flow()
    check_calorimeter()
    check_tags()
