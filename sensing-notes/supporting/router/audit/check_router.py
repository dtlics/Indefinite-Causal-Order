"""Single-photon router checks. Run with any Python 3, no external packages."""

from cmath import exp
from math import ceil, pi, sin, sqrt


def transducer(label, j, phase):
    if label == 0:
        return j, 1
    if label == j:
        return 0, exp(1j * phase)
    return label, 1


def network_branch(b, j, guess, x, theta):
    # R is the packet sent through the two boxes; S is protected mode memory.
    r, s = (0 if b == 0 else guess), guess
    r, a = transducer(r, j, x)
    hit = (b == 0 and r == guess) or (b == 1 and r == 0)
    if hit:
        r, c = transducer(r, j, x + theta)
        if b == 1:
            assert r == guess
            r = 0
        return hit, r, s, a*c
    if b == 0:
        r, s = s, r
    else:
        assert r == guess
        r = 0
    r, c = transducer(r, j, x + theta)
    if b == 1:
        r, s = s, r
    return hit, r, s, a*c


def audit_logical_gates():
    for d in (2,3,5,12):
        for j in range(1, d+1):
            for k in range(1, d+1):
                for x,theta in [(0,0),(.7,-.35),(1.32,2.4)]:
                    low = network_branch(0,j,k,x,theta)
                    high = network_branch(1,j,k,x,theta)
                    assert low[:3] == high[:3]
                    assert low[0] == (j==k)
                    goal = exp(-1j*theta) if j==k else 1
                    assert abs(high[3]/low[3]-goal)<1e-12
                    if j != k:
                        assert low[:3]==(False,k,j) and abs(low[3]-1)<1e-12


def audit_genie():
    for weights in ([.25]*4,[.72,.1,.14,.04]):
        delta = .7
        for sign in (-1,1):
            deviations=[]
            for site in range(len(weights)+1):
                overlap=0j
                for j,weight in enumerate(weights,1):
                    r0,a0 = transducer(site,j,.4)
                    r1,a1 = transducer(site,j,.4+sign*delta)
                    assert r0==r1
                    overlap += weight*a0.conjugate()*a1
                deviations.append(abs(overlap-1))
            assert abs(max(deviations)-max(weights)*abs(exp(1j*delta)-1))<1e-12
    for m in range(1,120):
        assert abs(exp(1j*m*delta)-1)<=m*abs(exp(1j*delta)-1)+1e-12


if __name__ == '__main__':
    audit_logical_gates()
    audit_genie()
    d, delta, visibility = 64, pi/16, .97
    ordered_floor=ceil((1-sqrt(8/9))*d/(2*sin(delta/2)))
    switch_success=(1+visibility**4*sin(4*delta/2))/2
    assert ordered_floor==19 and switch_success>2/3
    print('All branch unitaries, heralds and overlap factors verified.')
    print(f'd={d}, angular gap pi/16: four switched packets with iid '
          f'visibility {visibility} succeed with probability {switch_success:.8f}; '
          f'at least {ordered_floor} ideal ordinary packets are necessary.')
