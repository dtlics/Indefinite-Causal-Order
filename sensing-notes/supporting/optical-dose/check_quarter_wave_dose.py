"""Exact public-bypass and damage certificate for two Haar-aligned quarter waves.

Run with Python 3. No third-party packages or data files are required.
Tensor order is A-input A-output B-input B-output. The Choi convention is unnormalized.
"""

from fractions import Fraction as F


def add(*terms):
    return [[sum(entries) for entries in zip(*rows)] for rows in zip(*terms)]


def scale(a, c):
    return [[c*x for x in row] for row in a]


def product(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def outer(a,b):
    return [[x*y for y in b] for x in a]


def transpose(a):
    return list(map(list,zip(*a)))


def identity(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def positive(a):
    """Exact PSD test, including vanishing pivots."""
    assert a==transpose(a)
    if not a:
        return
    a00=a[0][0]
    assert a00>=0
    if a00==0:
        assert not any(a[0])
        positive([row[1:] for row in a[1:]])
    else:
        positive([[a[i][j]-F(a[i][0]*a[0][j],a00)
                   for j in range(1,len(a))] for i in range(1,len(a))])


def model():
    # Real vectors for vectorized I, X, Y/i, Z. Signed local rotations
    # use -i times each actual Pauli, fixing the double-Y sign below.
    bell = [[1,0,0,1],[0,1,1,0],[0,1,-1,0],[1,0,0,-1]]
    v = {(i,j):[a*b for a in s for b in t]
         for i,s in enumerate(bell) for j,t in enumerate(bell)}
    sing = [a-b+c for a,b,c in zip(v[1,1],v[2,2],v[3,3])]
    p0 = scale(outer(sing,sing),F(1,12))
    anti = [[a-b for a,b in zip(v[i,j],v[j,i])] for i,j in ((1,2),(2,3),(3,1))]
    p1 = scale(add(*(outer(w,w) for w in anti)),F(1,8))
    both = scale(add(*(outer(v[i,j],v[i,j]) for i in range(1,4) for j in range(1,4))),F(1,4))
    p2 = add(both,scale(p0,-1),scale(p1,-1))
    pi = scale(outer(v[0,0],v[0,0]),F(1,4))
    singles = scale(add(*(outer(v[0,i],v[0,i]) for i in range(1,4)),
                        *(outer(v[i,0],v[i,0]) for i in range(1,4))),F(1,4))
    j = add(pi,scale(singles,F(1,3)),scale(p1,F(1,6)),scale(p2,F(1,10)))
    pinv = add(pi,scale(singles,3),scale(p1,6),scale(p2,10))
    # E[n_i m_j]=x delta_ij/3. Only two conditional Choi coherences
    # depend linearly on x; all fourth-moment contributions are even.
    d0 = add(scale(outer(v[0,0],sing),-1),
             *(outer(v[i,0],v[0,i]) for i in range(1,4)))
    dj = scale(add(d0,transpose(d0)),F(1,12))
    assert product(product(j,pinv),j)==j
    return j,dj,pinv,p0


BASE_GAUGE = [
    [0, 0, 0, -4, 0, 0, 1, 0, 0, -1, 0, 0, -2, 0, 0, -6],
    [0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, -2, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 2, 0],
    [4, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 6, 0, 0, 2],
    [0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-7, 0, 0, -5, 0, 0, 0, 0, 0, 0, 0, 0, -7, 0, 0, -5],
    [0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0],
    [0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0],
    [-5, 0, 0, -7, 0, 0, 0, 0, 0, 0, 0, 0, -5, 0, 0, -7],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0],
    [2, 0, 0, 6, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 4],
    [0, 2, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -2, 0, 0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0],
    [-6, 0, 0, -2, 0, 0, -1, 0, 0, 1, 0, 0, -4, 0, 0, 0],
]

def kron(a,b):
    return [[a[i][j]*b[r][s] for j in range(len(a[0])) for s in range(len(b[0]))]
            for i in range(len(a)) for r in range(len(b))]


def trace_last(a):
    n = len(a)//3
    return [[sum(a[3*i+k][3*j+k] for k in range(3)) for j in range(n)] for i in range(n)]


def zero(n):
    return [[0] * n for _ in range(n)]


def lift_matrix(op, rows):
    # Sparse congruence, equivalent to applying rows @ op @ rows.T
    return [[sum(op[a][b] for a in la for b in lb) for lb in rows] for la in rows]


def verify():
    j, derivative, pseudoinverse, kernel = model()
    old=scale(BASE_GAUGE,F(1,36))
    corrected = [r.copy() for r in old]
    for i,jj,num in ((0,3,2),(0,6,1),(0,9,-1),(0,12,-2),(1,4,1),(1,7,3),
                     (1,13,-2),(2,8,3),(2,11,1),(2,14,2),(3,6,-1),(3,9,1),
                     (3,15,2),(4,13,-1),(6,12,-1),(6,15,1),(7,13,-3),
                     (8,14,-3),(9,12,1),(9,15,-1),(11,14,-1),(12,15,-2)):
        corrected[i][jj] += F(num,148)
        corrected[jj][i] -= F(num,148)
    # Congruence scales each vacuum input by sqrt(2), making all matrices rational.
    rows = [[0,3],[],[],[],[0],[1],[],[2],[3]]
    rowpair = [[4*a+b for a in la for b in lb] for la in rows for lb in rows]
    metric=[[2,0,0],[0,1,0],[0,0,1]]
    active=[[0,0,0],[0,1,0],[0,0,1]]
    # J_A = (1/3)I + (1/3)|I><I| for the unnormalized 2x2 Choi convention.
    scalar = [1,0,0,1]
    ja = lift_matrix(scale(add(identity(4),outer(scalar,scalar)),F(1,3)), rows)
    for dose, m in ((False, old),(True, corrected)):
        assert add(m,transpose(m)) == derivative
        assert product(m,kernel) == zero(16)
        h = scale(lift_matrix(product(product(m,pseudoinverse),transpose(m)),rowpair),4)
        if dose:
            k = F(11,16)
            yact = scale(add(identity(4),scale(outer(scalar,scalar),F(-1,2))),2*k/3)
            y=lift_matrix(yact,rows)
            out=add(kron(y,metric),scale(kron(ja,active),k),scale(trace_last(h),-1))
            positive(out)
            positive(add(scale(active,k),scale(trace_last(y),-1)))
        else:
            k = F(4,3)
            yold=scale([[16,0,0,-4],[0,20,0,0],[0,0,20,0],[-4,0,0,16]],F(1,27))
            y=lift_matrix(yold,rows)
            y[0][0]=F(8,3)
            positive(add(kron(y,metric),scale(trace_last(h),-1)))
            positive(add(scale(metric,k),scale(trace_last(y),-1)))
    print("Ordered FI <= 4/3 per pair and <= 11/16 per expected active traversal.")
    print("Switched FI = 3/2 per lossless pair, or 3/4 per active traversal.")
    tau, distance, visibility = F(19,20), F(1,10), F(9,10)
    loss_dose = 1-tau*tau
    ordinary = F(11,16)*tau/(1-tau)
    switched = F(3,2)*tau*tau/loss_dose
    visible = F(12)/(9-visibility*visibility)*tau*tau/loss_dose
    secant = 1/(1+distance*distance)+F(1,2)
    raw_risk_reduction = distance**4*tau*tau*secant
    ordinary_risk_bound = distance**4*loss_dose*ordinary/(1-distance*distance)
    assert switched/ordinary == F(152,143)
    assert visible/ordinary > F(10382,10000)
    assert raw_risk_reduction/ordinary_risk_bound > F(10453,10000)
    print("Local information per absorbed photon, switch and ordinary upper:",
          float(switched),float(ordinary))
    print("One-pair finite risk reductions at x=+/-0.1, switch and ordinary upper:",
          float(raw_risk_reduction),float(ordinary_risk_bound))


if __name__=="__main__":
    verify()
