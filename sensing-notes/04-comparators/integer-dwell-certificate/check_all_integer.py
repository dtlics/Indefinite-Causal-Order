"""Verify the chronological ceiling and the hybrid lower bound with rational intervals.

Run with standard Python in the sensing-notes collection. The adjacent thermal
certificate provides rational matrix operations, spherical moments and log bounds.
"""
import json
from fractions import Fraction as F
from itertools import product
from math import floor, ceil
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
LIBRARY = HERE.parents[1] / '02-open-systems/hidden-thermal-certificate'
sys.path.insert(0, str(LIBRARY))
from check_two_gap import Box, atanh_bounds
from verify_dephased import eye, add, scale, trans, mm, inv, pos, trlast, kron, model


def build_basis():
    # J is quadratic in E and B, and affine in the squared translation H.
    def j(e,b): return model(F(1-e),F(b),F(0))[0]
    base=j(0,0)
    def terms(plus,minus):
        linear=scale(add(plus,scale(minus,-1)),F(1,2))
        square=add(scale(add(plus,minus),F(1,2)),scale(base,-1))
        return linear,square
    l_e,q_e=terms(j(1,0),j(-1,0))
    l_b,q_b=terms(j(0,1),j(0,-1))
    cross=add(j(1,1),scale(j(1,0),-1),scale(j(0,1),-1),base)
    h=model(F(1),F(0),F(0))[1]
    return [base,l_e,l_b,q_e,q_b,cross,h]


def width_box(value, grid=10**13):
    return Box(F(floor(value*grid),grid),F(ceil(value*grid),grid))


def nearest(value, grid=10**11):
    return F(round(value*grid),grid)


def matrix_center(boxes,basis,norms):
    result = scale(eye(16),0)
    error=0
    for box,mat,norm in zip(boxes,basis,norms):
        center=nearest((box.lo+box.hi)/2)
        error+=max(abs(box.lo-center),abs(box.hi-center))*norm
        if center:
            result=add(result,scale(mat,center))
    return result,error


def read_sparse(entries,n,skew=False):
    mat=scale(eye(n),0)
    for i,j,c in entries:
        mat[i][j]=F(c,10**10);mat[j][i]= -mat[i][j] if skew else mat[i][j]
    return mat


def quantities(u,power,y,base_log,h):
    # At the two gaps sqrt(E) is exactly .994^(31y) or .994^(11y).
    root=F(497,500)**(power*y)
    e=width_box(root**2);b=width_box(F(3,20)**y*root)
    L=base_log*(2*power*y)
    dL=L*(h-F(46814,100000)); de=-dL*e
    db=b*(Box(F(35761,100000)*y)-dL/2)
    H=(1-e)*(1-e)*u*u
    dh=-2*H*h-2*(1-e)*de*u*u
    return [Box(1),e,b,e*e,b*b,e*b,H],[Box(0),de,db,2*e*de,2*b*db,e*db+b*de,dh]


def verify_gap(u,gi,power,records,basis,norms):
    h=atanh_bounds(u)*((1-u*u)/u)
    base_log=2*atanh_bounds(F(3,997))
    bound=F(975,100000)
    for y in range(1,160):
        jb,db=quantities(u,power,y,base_log,h)
        j,j_error=matrix_center(jb,basis,norms)
        d,d_error=matrix_center(db,basis,norms)
        # The lifted Schur LMI has two diagonal J copies and horizontal parity rows of D.
        # The norm of its perturbation is at most J_error + sqrt(2)*D_error.
        eps=F(1,10**7)
        assert j_error+2*d_error<eps
        rec=records.get((gi,y))
        if rec:
            skew=read_sparse(rec['skew'],16,True)
            skew=add(skew,scale(kron(trlast(skew),eye(2)),F(-1,2)))
            Y=read_sparse(rec['dual'],4)
        else:
            skew=scale(eye(16),0)
            Y=scale(eye(4),(bound*y-F(1,10**8))/2)
        assert trlast(skew)==scale(eye(8),0)
        pos(add(scale(eye(2),bound*y),scale(trlast(Y),-1)))
        jlow=add(j,scale(eye(16),-eps));pos(jlow)
        q=add(d,scale(skew,2));Q=mm(mm(q,inv(jlow)),trans(q))
        pos(add(kron(Y,eye(2)),scale(eye(8),-eps),scale(trlast(Q),-1)))
    print('Verified finite settings, gap',u,flush=True)


def verify_long_time(u,power):
    # E, B, yE and yB decrease for y>=160. L=L1*y and L(160)>1.
    h=atanh_bounds(u)*((1-u*u)/u)
    L=2*atanh_bounds(F(3,997))*(2*power*160)
    assert L.lo>1 and max(abs(h.lo-F(46814,100000)),abs(h.hi-F(46814,100000)))<1
    E=width_box(F(497,500)**(2*power*160)).hi
    B=width_box(F(3,20)**160*F(497,500)**(power*160)).hi
    dE=L.hi*E
    dB=(F(35761,100000)*160+L.hi/2)*B
    du=u*h.hi
    eps=E+2*B
    delta=du*E/2+dE+2*dB
    lambda_min=(1-u*u)/4-(2+eps)*eps
    slope=u*du/2+2*(1+eps)*delta+du*eps
    assert lambda_min>F(28,1000) and slope<F(1,10)
    assert 4*slope**2/lambda_min/160<F(975,100000)


def hybrid_lower(long_dwell, visibility):
    matrix=[[Box(0) for _ in range(3)] for _ in range(3)]
    base_log=2*atanh_bounds(F(3,997))
    for kind,u,k,y,pairs in [('switch',F(1,3),31,1,10),('bell',F(31,33),11,1,3),
                             ('mixed',F(31,33),11,long_dwell,2)]:
        h=atanh_bounds(u)*((1-u*u)/u)
        L=base_log*(2*k*y)
        root=F(497,500)**(k*y)
        E=width_box(root**2);B=width_box(F(3,20)**y*root)
        g=1-E
        H=g*g*u*u
        S=(3-2*B*B-E*E)/4
        P=g*(1-B)/2-(g*g+H)/8
        dark=visibility*P+(1-visibility)*S/2
        if kind=='switch':
            probs=[1-S,dark,S-dark]
        elif kind=='bell':
            p=(1+2*B+E)/4
            probs=[p,1-p]
        else:
            p=(1-H)/4
            probs=[p,1-p]
        derivatives=[]
        for i,dL in enumerate([L*h,L,Box(0)]):
            dE=-E*dL; dg=-dE
            dB=B*((y if i==2 else 0)-dL/2)
            dH=2*g*dg*u*u-(2*H*h if i==0 else 0)
            dS=-B*dB-E*dE/2
            dP=(dg*(1-B)-g*dB)/2-(2*g*dg+dH)/8
            dDark=visibility*dP+(1-visibility)*dS/2
            if kind=='switch':
                dy=[-dS,dDark,dS-dDark]
            else:
                dp=(2*dB+dE)/4 if kind=='bell' else -dH/4
                dy=[dp,-dp]
            derivatives.append(dy)
        for i,j in product(range(3),repeat=2):
            added=sum(a*b/p for a,b,p in zip(derivatives[i],derivatives[j],probs))
            matrix[i][j]+=pairs*(2 if kind=='bell' else 1)*added
    tt,tk,tb=matrix[0]
    kk,kb,bb=matrix[1][1],matrix[1][2],matrix[2][2]
    determinant=kk*bb-kb*kb
    assert determinant.lo>0
    profiled=tt-(bb*tk*tk-2*kb*tk*tb+kk*tb*tb)/determinant
    return profiled/(13+2*long_dwell)


if __name__=='__main__':
    basis=build_basis()
    # The constant term is a normalized comb. All six other coefficients
    # are homogeneous causal tangents even when their scalar weights vary.
    for index, coefficient in enumerate(basis):
        marginal = trlast(coefficient)
        first = scale(trlast(marginal), F(1, 2))
        assert marginal == kron(first, eye(2))
        assert trlast(first) == scale(eye(2), int(index == 0))
    norms=[max(sum(abs(x) for x in row) for row in m) for m in basis]
    records={(r['gap'],r['dwell']):r for r in json.loads((HERE/'dwell-witnesses.json').read_text())}
    for u,gi,power in ((F(1,3),0,31),(F(31,33),1,11)):
        verify_gap(u,gi,power,records,basis,norms)
        verify_long_time(u,power)
    print('All integer dwell settings have coherent-memory rate at most 0.00975 per 2t.')
    for y,v,threshold in ((23,F(19,20),F(1023783,10**8)),(22,F(1),F(1041494,10**8))):
        value=hybrid_lower(y,v)
        assert value.lo>threshold
        print(f'Hybrid, visibility {float(v):g}: [{float(value.lo):.11f}, {float(value.hi):.11f}].')
