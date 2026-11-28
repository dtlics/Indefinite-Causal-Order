"""Two pulsed tidal lenses and a one-dimensional endpoint receiver. Standard library."""
from fractions import Fraction as F
from math import erf,sqrt


def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def blocks(a,b,c,d):
    return [u+v for u,v in zip(a,b)]+[u+v for u,v in zip(c,d)]


def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def scale(k,m):
    return [[k*x for x in row] for row in m]


def add(*matrices):
    return [[sum(col) for col in zip(*rows)] for rows in zip(*matrices)]


def trans(m):
    return [list(col) for col in zip(*m)]


def fly(n,t):
    i=eye(n)
    return blocks(i,scale(t,i),scale(0,i),i)


def lens(g):
    i=eye(len(g))
    return blocks(i,scale(0,i),g,i)


def history(*chronology):
    s=eye(len(chronology[0]))
    for gate in chronology:
        s=matmul(gate,s)
    return s


def cross(s):
    n=len(s)//2
    return [row[n:] for row in s[:n]]


def test_2d():
    g1,g2,T=F(2,5),F(3,7),F(5,4)
    a=scale(g1,[[1,0],[0,-1]])
    b=scale(g2,[[0,1],[1,0]])
    for t1,t2 in [(T/3,2*T/3),(T/6,3*T/4)]:
        s=history(fly(2,t1),lens(a),fly(2,t2-t1),lens(b),fly(2,T-t2))
        r=history(fly(2,T-t2),lens(b),fly(2,t2-t1),lens(a),fly(2,t1))
        B=add(scale(T,eye(2)),scale(t1*(T-t1),a),scale(t2*(T-t2),b),
              scale(t1*(t2-t1)*(T-t2),matmul(b,a)))
        assert cross(s)==B and cross(r)==trans(B)
        assert B[1][0]-B[0][1]==2*g1*g2*t1*(t2-t1)*(T-t2)
        # Chronological +/- velocity recoil extracts each column. Uniform shifts cancel.
        base=[[F(3,11)],[F(-7,5)],[F(4,9)],[F(2,3)]]
        for i in range(2):
            dv=F(5,9)
            kick=[[int(j==2+i)*dv] for j in range(4)]
            pos=matmul(s,add(base,kick))
            neg=matmul(s,add(base,scale(-1,kick)))
            assert [(pos[j][0]-neg[j][0])/(2*dv) for j in range(2)]==[B[j][i] for j in range(2)]


def test_1d():
    T,g=F(1),F(1,4)
    matrices=[]
    for h in (1,-1):
        s=history(lens([[h*g]]),fly(1,T),lens([[-h*g]]))
        assert s==[[1+h*g*T,T],[-g*g*T,1-h*g*T]]
        matrices.append(s)
    var_x=var_v=F(1)
    variances=[(s[0][0]-1)**2*var_x+s[0][1]**2*var_v for s in matrices]
    assert variances[0]==variances[1]
    vrec=F(4)
    p=0
    for s in matrices:
        spread=sqrt(float(s[1][0]**2*var_x+s[1][1]**2*var_v))
        p+=(1+erf(float(g*T*vrec)/(sqrt(2)*spread)))/4
    assert .84<p<.86
    return p


if __name__=="__main__":
    test_2d()
    # Integrals of t*min(t,2-t) on the two halves at t_p=1.
    early=F(1,3)
    late=(F(4)-F(8,3))-(1-F(1,3))
    assert early+late==1 and early-late==F(-1,3)
    print("Exact transfer identities and conventional recoil differences verified.")
    print("One-packet momentum-threshold success:",test_1d())
