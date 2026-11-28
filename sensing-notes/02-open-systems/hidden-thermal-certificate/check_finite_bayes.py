"""One-pair finite-temperature decision certificates in exact rational arithmetic."""
import json
from fractions import Fraction as F
from pathlib import Path
from verify_dephased import add,eye,kron,model,pos,scale,trlast

def read(entries,n):
    out=scale(eye(n),0)
    for i,j,k in entries:
        out[i][j]=out[j][i]=F(k,10**11)
    return out

def contact(q,u,b0):
    a=q*q
    g,b=1-a,q*b0
    j,_=model(g,b,u*u)
    p=g*(1-b)/2-g*g*(1+u*u)/8
    s=(3-2*b*b-a*a)/4
    return j,[1-s,p,s-p]

def case(hot,cold,prior,upper,witness):
    jh,ph=contact(*hot,F(1,20))
    jc,pc=contact(*cold,F(1,20))
    d=add(scale(jh,prior),scale(jc,prior-1))
    x=read(witness["X"],16)
    y=read(witness["Y"],4)
    pos(x)
    pos(add(x,scale(d,-1)))
    pos(add(kron(y,eye(2)),scale(trlast(x),-1)))
    pos(add(scale(eye(2),upper),scale(trlast(y),-1)))
    signed=[prior*h-(1-prior)*c for h,c in zip(ph,pc)]
    assert signed[1]>0>max(signed[0],signed[2])
    ordinary=1-prior+upper
    ideal=1-prior+signed[1]
    vis=F(9,10)
    noisy_gain=vis*signed[1]+(1-vis)*(2*prior-1)/2
    noisy=1-prior+noisy_gain
    ordinary_tpr=(upper+(1-prior)*pc[1])/prior
    assert noisy>ordinary and ordinary_tpr<ph[1]
    print(f"pi_hot={float(prior):.2f}, switch success {float(ideal):.9f}, ordered <= {float(ordinary):.9f}")
    print(f" control-only success with V=.9 {float(noisy):.9f}")
    print(f" at FPR {float(pc[1]):.9f}, switch TPR {float(ph[1]):.9f}, ordered <= {float(ordinary_tpr):.9f}")

if __name__=="__main__":
    rows=json.loads(Path(__file__).with_name("finite_bayes.json").read_text())
    broad=((F(9,10)**4,F(6,25)),(F(9,10),F(24,25)))
    twice=((F(24,25)**8,F(1,2)),(F(24,25)**5,F(4,5)))
    cases=((broad,F(1,2),F(66303,10**6)),(broad,F(43,100),F(32025,10**6)),
           (twice,F(1,2),F(24695,10**6)))
    for (args,prior,upper),witness in zip(cases,rows):
        case(*args,prior,upper,witness)
