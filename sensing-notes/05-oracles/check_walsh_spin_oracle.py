"""Verify the fixed spin-block Walsh channel, one-query optimum and exact plurality law."""
from itertools import product
from math import ceil, comb, factorial, log, log2, sqrt


def sign(x, u):
    return 1 - 2 * ((x & u).bit_count() % 2)


def best_one(m, c):
    balance = c*c*(m-2)
    off = c*sqrt(m-1)
    top = (balance + sqrt(balance*balance + 4*off*off))/2
    q = top*top/(top*top + off*off) if c else 0.0
    return (1+top)/m, q


def check_one():
    for m in (2,4,8,64):
        for c in (0,.12,.35,.95**4,1):
            p,q=best_one(m,c)
            spectrum = [sqrt(1-q)] + [c*sqrt(q/(m-1))]*(m-1)
            for y in range(m):
                value=sum(sign(x,y)*z for x,z in enumerate(spectrum))**2/m + (1-c*c)*q/m
                assert abs(value-(p if y==0 else (1-p)/(m-1)))<2e-14
            for n in range(1001):
                w=n/1000
                obj=((sqrt(1-w)+c*sqrt((m-1)*w))**2+(1-c*c)*w)/m
                assert obj<=p+2e-14


def chance_given_hits(hits, errors, rivals):
    """Spread errors uniformly among rival words and break tied pluralities fairly."""
    if hits==0:
        return 1/(rivals+1) if errors==0 else 0.0

    def visit(size,left,occupied,counts_factor,slot_factor,ties):
        if left==0:
            ways=factorial(rivals)//factorial(rivals-occupied)
            return ways*factorial(errors)/(rivals**errors*counts_factor*slot_factor*(1+ties))
        if size>hits or size>left or occupied==rivals:
            return 0.0
        return sum(visit(size+1,left-n*size,occupied+n,counts_factor*factorial(n),
                         slot_factor*factorial(size)**n,ties+(n if size==hits else 0))
                   for n in range(min(left//size,rivals-occupied)+1))

    return visit(1,errors,0,1,1,0)


def plurality(m, p, n):
    return sum(comb(n,k)*p**k*(1-p)**(n-k)*chance_given_hits(k,n-k,m-1) for k in range(n+1))


def check_plurality():
    for n in (1,2,3,4,5):
        weights=[.54,.23,.23]
        exact=0.0
        for record in product(range(3),repeat=n):
            votes=[record.count(v) for v in range(3)]
            if votes[0]==max(votes):
                prob=1.0
                for v in record:
                    prob*=weights[v]
                exact+=prob/votes.count(votes[0])
        assert abs(exact-plurality(3,weights[0],n))<5e-14
    m,c=64,.95**4
    active=c*c+(1-c*c)/m
    best,q=best_one(m,c)
    print(f'64 addresses: active one block {active:.9f}; controlled optimum {best:.9f}; active weight {q:.9f}.')
    for n in (3,5,7):
        print(f'{n} blocks: active optimal {plurality(m,active,n):.9f}, controlled attainable {plurality(m,best,n):.9f}.')
    error=1-plurality(m,active,5)
    h=lambda p: -p*log2(p)-(1-p)*log2(1-p)
    lower=(log2(m)-h(error)-error*log2(m-1))/(1-h((1-c)/2))
    assert ceil(lower)==10
    print(f'Classical-address Fano lower bound: {lower:.7f}, rounded up to {ceil(lower)} blocks.')


def check_sparse():
    m=64
    # A sign-valued function with four nonzero Fourier coefficients.
    g=[-1 if (x & 5).bit_count()%2 and (x & 42).bit_count()%2 else 1 for x in range(m)]
    coeff=[sum(z*sign(x,y) for x,z in enumerate(g))/m for y in range(m)]
    s=sum(a!=0 for a in coeff)
    assert s==4
    c=.95**4
    powers=[c*c*a*a+(1-c*c)/m for a in coeff]
    assert abs(sum(powers)-1)<1e-13
    # Impose deterministic perturbations inside the certified estimation error radius.
    eps=1/(4*s)
    est=[a + eps*(-1)**y for y,a in enumerate(coeff)]
    kept=[(y,a) for y,a in enumerate(est) if abs(a)>=2*eps]
    for x in range(m):
        reconstructed=sum(a*sign(x,y) for y,a in kept)
        assert g[x]*reconstructed>0
    delta=.05
    scans=ceil(4*s*s*log(2*s/delta)/c**2)
    reads=ceil(32*s*s*log(4*scans/delta)/c**2)
    print(f'Sparse example: {s} frequencies, 64 reconstructed bits, generic 95% bound {scans}+{reads} blocks.')


if __name__=='__main__':
    check_one()
    check_plurality()
    check_sparse()
