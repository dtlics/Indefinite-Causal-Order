"""Exact one-pair Bayesian thermometry verifier using squared temperature loss."""
from pathlib import Path
from fractions import Fraction as F
import json
from verify_davies import add,scale,model,switch_bins,exact_upper,read,eye,inv,mm,trlast,kron,trans,trace,pos


def rows():
    # Binary labels ±1 in the affine temperature coordinate. For the triple
    # T/(Delta/log 2) equals 1, 1/2, 1/4 exactly.
    yield "two",F(24,25),[(F(3,4),1,-1),(F(3,32),8,1)],F(1,8),F(1,8)
    yield "wide",F(49,50),[(F(3,4),1,-1),(F(1,32),24,1)],F(1,8),F(1,8)
    yield "three",F(199,200),[(F(1,3),45,1),(F(3,5),25,F(1,2)),(F(15,17),17,F(1,4))],F(1,16),F(3,16)


def problem(w,points,blo,bhi):
    bprior=[(blo,F(1,6)),((blo+bhi)/2,F(2,3)),(bhi,F(1,6))] if bhi>blo else [(blo,F(1))]
    mean=sum(F(t) for u,e,t in points)/len(points)
    variance=sum((t-mean)**2 for u,e,t in points)/len(points)
    process=[];centered=[]; probs=[0]*3; diffs=[0]*3
    # J and the switch probabilities are quadratic in b0, so Simpson's rule
    # implements the entire uniform nuisance prior exactly.
    for u,e,t in points:
        root=w**e;g=1-root**2
        for b0,weight in bprior:
            weight/=len(points); b=b0*root;r=u*u
            j,_=model(g,b,r); p,_=switch_bins(g,b,r,0,0,0)
            process.append(scale(j,weight)); centered.append(scale(j,weight*(t-mean)))
            for i in range(3):
                probs[i]+=weight*p[i]
                diffs[i]+=weight*p[i]*(t-mean)
    return add(*process),add(*centered),probs,diffs,variance


def noisy(p,v):
    return [p[0],(1+v)*p[1]/2+(1-v)*p[2]/2,(1+v)*p[2]/2+(1-v)*p[1]/2]


def lower_ordered(j,d,row,den):
    s=read(row["S"],8,den)
    correction=add(scale(eye(4),F(1,2)),scale(trlast(s),-1))
    s=add(s,kron(correction,scale(eye(2),F(1,2))))
    pos(s);assert trlast(s)==scale(eye(4),F(1,2))
    t=kron(s,eye(2));w=read(row["W"],16,den)
    assert trace(mm(t,j))==1
    return 2*trace(mm(d,w))-trace(mm(mm(mm(j,w),inv(t)),w))


def verify():
    certs=json.loads(Path(__file__).with_name("squared_loss_bounds.json").read_text())
    for label,w,points,blo,bhi in rows():
        j,d,p,ds,var=problem(w,points,blo,bhi)
        row=certs[label];den=row["den"]
        upper=exact_upper(j,[d],row["upper"],den)
        low=lower_ordered(j,d,row,den)
        assert low<=upper
        print(label,"ordinary normalized risk",(float(1-upper/var),float(1-low/var)))
        for worst in (F(1),F(19,20),F(9,10)):
            p0,d0=noisy(p,worst),noisy(ds,worst)
            estimator=[y/x for y,x in zip(d0,p0)]
            # For this fixed estimator the reward is affine in uncalibrated
            # visibility. The minimum over [worst,1] occurs at either end.
            def score(vis):
                q,dv=noisy(p,vis),noisy(ds,vis)
                return sum(2*x*y-x*x*z for x,y,z in zip(estimator,dv,q))
            sw=min(score(worst),score(1))
            assert sw>upper
            print(f"  V≥{float(worst):.2f}: switch normalized risk≤{float(1-sw/var):.10f}; "
                  f"guaranteed total risk reduction≥{float((sw-upper)/(var-upper)):.10f}; "
                  f"prior variance reduction ratio≥{float(sw/upper):.8f}")


if __name__=="__main__":
    verify()
