"""Exact-rational anisotropy sensing certificates for identical noise channels.

Pure Python standard library. Tensor convention Ai,Ao,Bi,Bo, computational
basis. The certificate is a convenient feasible point, not an optimizer.
"""
from fractions import Fraction as F


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def scaled(m, a):
    return [[a*v for v in row] for row in m]


def plus(*ms):
    return [[sum(v) for v in zip(*rows)] for rows in zip(*ms)]


def kron(m, n):
    return [[a*b for a in row for b in col] for row in m for col in n]


def outer(v):
    return [[a*b for b in v] for a in v]


def mm(m,n):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*n)] for row in m]


def trace_last(m):
    n = len(m)//2
    return [[m[2*i][2*j]+m[2*i+1][2*j+1] for j in range(n)] for i in range(n)]


def inv(m):
    n = len(m)
    mat = [row + ident for row,ident in zip(m,eye(n))]
    for j in range(n):
        # The pivot exists and is positive for our positive definite J.
        assert mat[j][j]>0
        mat[j] = [F(x,mat[j][j]) for x in mat[j]]
        for i in range(n):
            if i != j:
                a = mat[i][j]
                mat[i] = [x-a*y for x,y in zip(mat[i],mat[j])]
    return [row[n:] for row in mat]


def check_pd(m):
    if not m:
        return
    assert m == [list(row) for row in zip(*m)]
    assert m[0][0] > 0
    check_pd([[m[i][j]-F(m[i][0]*m[j][0],m[0][0]) for j in range(1,len(m))]
              for i in range(1,len(m))])


def endpoints(c):
    # Unnormalized real vectors for I,X,Y/i,Z. In P0 the double-Y term
    # carries a minus sign; P1 compares terms with identical overall phase.
    bell = [[1,0,0,1],[0,1,1,0],[0,1,-1,0],[1,0,0,-1]]
    v = {(i,j): [a*b for a in u for b in w]
         for i,u in enumerate(bell) for j,w in enumerate(bell)}
    p0 = scaled(outer([a-b+c for a,b,c in zip(v[1,1],v[2,2],v[3,3])]),F(1,12))
    p1 = scaled(plus(*(outer([a-b for a,b in zip(v[i,j],v[j,i])])
                       for i in range(1,4) for j in range(i+1,4))),F(1,8))
    both = scaled(plus(*(outer(v[i,j]) for i in range(1,4) for j in range(1,4))),F(1,4))
    p2 = plus(both,scaled(p0,-1),scaled(p1,-1))
    common = plus(scaled(outer(v[0,0]),(1-c)**2),
                  scaled(plus(*(outer(v[0,i]) for i in range(1,4)),
                              *(outer(v[i,0]) for i in range(1,4))),c*(1-c)/3))
    return (plus(common,scaled(p0,4*c*c/3),scaled(p2,8*c*c/15)),
            plus(common,scaled(p1,2*c*c/3),scaled(p2,2*c*c/5)))


def verify(c,gauge,y_coeff):
    j0,j1 = endpoints(c)
    j = plus(scaled(j0,F(3,4)),scaled(j1,F(1,4)))
    dj = plus(j1,scaled(j0,-1))
    check_pd(j)
    # Q=dC C^T in a locally chosen purification. Q+Q^T=dJ.
    q = scaled(dj,F(1,2))
    upper_triangle = [(0,6,-1),(0,9,1),(1,4,1),(1,7,1),(2,8,-1),(2,11,-1),
                      (3,6,-1),(3,9,1),(4,7,-2),(4,13,1),(6,12,-1),(6,15,-1),
                      (7,13,1),(8,11,2),(8,14,-1),(9,12,1),(9,15,1),(11,14,-1)]
    for i,k,sign in upper_triangle:
        adjustment = sign*gauge
        q[i][k] += adjustment
        q[k][i] -= adjustment
    assert plus(q,zip(*q))==dj
    assert trace_last(q)==scaled(eye(8),0)
    h = scaled(mm(mm(q,inv(j)),list(zip(*q))),4)
    # In this Choi convention P_triplet=I-|I>><<I|/2.
    p = plus(eye(4),scaled(outer([1,0,0,1]),F(-1,2)))
    eps = F(1,10**9)
    y = plus(scaled(p,y_coeff),scaled(eye(4),eps))
    check_pd(plus(kron(y,eye(2)),scaled(trace_last(h),-1)))
    upper_t = F(3,2)*y_coeff+2*eps
    assert trace_last(y)==scaled(eye(2),upper_t)
    return upper_t


def effective(c,t,visibility=F(1)):
    masses=[(1-c)**2+c*c*(1-t),2*c*(1-c),c*c*t]
    dt=[-c*c,0,c*c]
    dc=[-2*(1-c)+2*c*(1-t),2*(1-2*c),2*c*t]
    if visibility<1:
        flip=(1-visibility)/2
        def mix(values):
            a,b,h=values
            return [a,(1-flip)*b+flip*h,flip*b+(1-flip)*h]
        masses,dt,dc=map(mix,(masses,dt,dc))
    ip=lambda x,y: sum(a*b/p for a,b,p in zip(x,y,masses))
    profile=ip(dt,dt)-ip(dt,dc)**2/ip(dc,dc)
    if visibility==1:
        closed=c*c/(t+t*t*c*(2-3*c)/(1-2*c)**2)
        assert profile==closed
    return profile


if __name__ == "__main__":
    rows=[(F(1,20),F(148322,10**9),F(49985,10**7),F(1296,1000)),
          (F(1,10),F(594063,10**9),F(200277,10**7),F(1248,1000)),
          (F(1,5), F(2383687,10**9),F(80434,10**6),F(1110,1000)),
          (F(1,4), F(3731553,10**9),F(125984,10**6),F(1007,1000))]
    for c,g,y,minimum in rows:
        u=verify(c,g,y)
        fs=effective(c,F(1,4))
        ratio=fs/u
        assert ratio>minimum
        print(f"q<={c}, t<=1/4: corner F_ord<={u}, F_switch,eff={fs}, "
              f"uniform gain>={ratio} ({float(ratio):.8f}x)")
        if c in (F(1,20),F(1,10)):
            visibility=F(997,1000) if c==F(1,20) else F(995,1000)
            noisy=effective(c,F(1,4),visibility)
            assert noisy>u
            print(f"  At the corner with V={visibility}, exact gain "
                  f">={noisy/u} ({float(noisy/u):.8f}x)")
