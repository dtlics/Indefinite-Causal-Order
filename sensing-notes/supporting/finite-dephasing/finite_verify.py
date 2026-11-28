"""Exact finite-time spin-1 dual checks, including whole intervals.

Requires Python 3 and the accompanying spin-axis checker. No numerical libraries.
"""
from fractions import Fraction as F
from math import factorial, prod, isqrt, comb
from pathlib import Path
import json, sys

HERE=Path(__file__).resolve().parent
for directory in [HERE.parent/"symmetry",HERE.parents[1]/"round3"/"symmetry"]:
    if (directory/"verify_duals.py").is_file():
        sys.path.insert(0,str(directory))
        break
from verify_duals import cg_sq,legendre_der,tri,six_square,positive


def cg_sign(a,b,k,r):
    if not abs(a-b)<=k<=a+b or k<r or b<r: return 0
    s=F(0)
    for z in range(a+b+k+2):
        den=[z,a+b-k-z,a-z,b+r-z,k-b+z,k-a-r+z]
        if min(den)>=0: s+=F((-1)**z,prod(factorial(i) for i in den))
    return int(s>0)-int(s<0)


def axis_moments(t):
    rows=[[1+(4*t+2*t**4)/3,0,None],[0,1-t**4,0],[None,0,1-4*t/3+t**4/3]]
    result={}
    for a in range(3):
        for aa in range(3):
            x=rows[a][aa]
            if x is None: result[a,aa]=(-1,F(2,9)*(t**4-t)**2)
            else: result[a,aa]=(int(x>0)-int(x<0),x*x)
    return result


def radial_terms(k,ab,x,t):
    ta,tb=t if isinstance(t,tuple) else (t,t)
    moments_a,moments_b=axis_moments(ta),axis_moments(tb)
    def amplitude(a,b,r):
        der=legendre_der(b,r,x)
        return (cg_sign(a,b,k,r)*((der>0)-(der<0)),
                cg_sq(a,b,k,r)*F(factorial(b-r),factorial(b+r))*(1-x*x)**r*der**2)
    result=[]
    for a,b in ab:
        row=[]
        for aa,bb in ab:
            sA,mA=moments_a[a,aa]; sB,mB=moments_b[b,bb]
            terms=[]
            for r in range(min(b,bb,k)+1):
                mult=1 if r==0 else 1+(-1)**(a+b+aa+bb)
                s1,q1=amplitude(a,b,r); s2,q2=amplitude(aa,bb,r)
                terms.append((sA*sB*s1*s2*mult,mA*mB*q1*q2))
            row.append(terms)
        result.append(row)
    return result


def switch_prob(x,t):
    ta,tb=t if isinstance(t,tuple) else (t,t)
    ua=(1-ta)/2; va=(3-4*ta+ta**4)/8
    ub=(1-tb)/2; vb=(3-4*tb+tb**4)/8
    return F(8,3)*((1-x*x)*ua*ub-(1-x*x)**2*va*vb)


def interpolation(n=8):
    """Map evaluations at 0,1/n,...,1 to Bernstein coefficients by exact inversion."""
    m=[[F(comb(n,i))*F(j,n)**i*(1-F(j,n))**(n-i) for i in range(n+1)]+
       [F(int(k==j)) for k in range(n+1)] for j in range(n+1)]
    for i in range(n+1):
        p=next(j for j in range(i,n+1) if m[j][i])
        m[i],m[p]=m[p],m[i]
        pivot=m[i][i]; m[i]=[v/pivot for v in m[i]]
        for j in range(n+1):
            if i==j: continue
            coeff=m[j][i]; m[j]=[v-coeff*w for v,w in zip(m[j],m[i])]
    return [row[n+1:] for row in m]


def vweights(doc):
    if "rectangle" in doc:
        a,b=map(F,doc["rectangle"])
        i,j=doc["index"]; mat=interpolation(4)
        return [((a+F(v,4)*(b-a),a+F(w,4)*(b-a)),pv*pw)
                for v,pv in enumerate(mat[i]) if pv
                for w,pw in enumerate(mat[j]) if pw]
    if "interval" not in doc: return [(F(doc["r"]),F(1))]
    a,b=map(F,doc["interval"])
    return [(a+F(j,8)*(b-a),v) for j,v in enumerate(interpolation()[doc["index"]])]


def parameter_samples(doc):
    if "angle_range" in doc:
        low,high=map(F,doc["angle_range"])
        t=F(doc["r"])
        return [(t,low+F(i,4)*(high-low),w)
                for i,w in enumerate(interpolation(4)[doc["index"]]) if w]
    return [(t,F(doc["x"]),w) for t,w in vweights(doc)]


def verify(doc):
    d=3; j=2; den=doc["den"]; prec=2**78
    x,fp=F(doc["x"]),F(doc["fp"]); lam=F(doc["lambda"],den)
    assert doc["d"]==3 and 0<=x<=1 and fp>=0 and lam>=0
    vals=parameter_samples(doc); sl=sum(abs(w) for _,_,w in vals)
    yy=[F(v,den) for v in doc["y"]]
    Ys={int(k):[[F(v,den) for v in row] for row in Y] for k,Y in doc["Y"].items()}
    def root(q):return F(isqrt(q.numerator*prec**2//q.denominator),prec)
    paths={}
    for a in range(d):
        for c in range(abs(2*a-j),2*a+j+1,2): paths.setdefault(c,[]).append(a)
    blocks={}
    for k in range(5):
        ac=[(a,c) for c,al in paths.items() if tri(c,j,2*k) for a in al]
        ab=[(a,b) for a in range(d) for b in range(d) if tri(2*a,2*b,2*k) and (fp>0 or (a+b-k)%2)]
        blocks[k]=ac; Y=Ys[k]
        assert len(Y)==len(ac) and all(Y[i][l]==Y[l][i] for i in range(len(ac)) for l in range(len(ac)))
        positive(Y)
        if not ab: continue
        V=[]
        for a,c in ac:
            row=[]
            for aa,b in ab:
                if aa!=a: row.append(F(0)); continue
                sg,sq=six_square(2*a,j,c,j,2*k,2*b)
                row.append((-1)**(a+j+k)*sg*root(sq*(c+1)*(2*b+1)))
            V.append(row)
        YV=[[sum(Y[i][l]*V[l][b] for l in range(len(ac))) for b in range(len(ab))] for i in range(len(ac))]
        G=[[sum(V[l][i]*YV[l][b] for l in range(len(ac))) for b in range(len(ab))] for i in range(len(ab))]
        for t,alt,mult in vals:
            for theta,wm in [(alt,-mult),(F(1),lam*mult)]:
                if not wm: continue
                W=radial_terms(k,ab,theta,t)
                for i,row in enumerate(W):
                    for l,terms in enumerate(row):
                        G[i][l]+=wm*sum(s*root(q) for s,q in terms)
        # |V_true|,|V_mid|<=1. Each W entry has sum of absolute radical multiplicities <=5.
        err=(2*sum(abs(e) for row in Y for e in row)+5*sl*(1+lam))*len(ab)/prec
        for i in range(len(ab)): G[i][i]-=err
        positive(G)
    for c,al in paths.items():
        S=[[F(0) for _ in al] for _ in al]
        for i,a in enumerate(al): S[i][i]=F(c+1,2*a+1)*yy[a]
        for k,ac in blocks.items():
            if (al[0],c) not in ac:continue
            for i,a in enumerate(al):
                for l,b in enumerate(al): S[i][l]-=Ys[k][ac.index((a,c))][ac.index((b,c))]
        positive(S)
    upper=sum(yy)/d+fp*lam
    sw=sum(w*(fp+(1-2*fp)*switch_prob(alt,t)) for t,alt,w in vals)
    return upper,sw


if __name__=="__main__":
    files=sys.argv[1:] or sorted(HERE.glob("finite*.json"))
    for file in files:
        data=json.loads(Path(file).read_text())
        if isinstance(data,list):
            if "rectangle" in data[0]:
                group="rectangle"
                assert len(data)==25 and {tuple(q["index"]) for q in data}=={(i,j) for i in range(5) for j in range(5)}
            elif "angle_range" in data[0]:
                group="angle_range"
                assert len(data)==5 and {q["index"] for q in data}==set(range(5))
                assert all(q["r"]==data[0]["r"] for q in data)
            else:
                group="interval"
                assert len(data)==9 and {q["index"] for q in data}==set(range(9))
            assert all([q[s] for s in ("x","fp",group,"lambda","den")]==
                       [data[0][s] for s in ("x","fp",group,"lambda","den")] for q in data)
            pairs=[verify(q) for q in data]
            assert all(u>0 and s>u for u,s in pairs)
            print(Path(file).name,"all coefficients certified; uniform gain >=",
                  f"{float(min(s/u for u,s in pairs)):.8f}", flush=True)
        else:
            upper,sw=verify(data)
            assert 0<upper<sw
            print(Path(file).name,"ordinary <=",upper,"switch",sw,"gain >=",
                  f"{float(sw/upper):.8f}", flush=True)
