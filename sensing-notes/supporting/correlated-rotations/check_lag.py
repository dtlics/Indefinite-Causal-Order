"""Exact cover for chronological strategies over all capture delays. Standard library."""
import json
from fractions import Fraction as F
from pathlib import Path
from check_covariance import (choi,eye,scaled,plus,transpose,kron,multiply,
                              trlast,inverse,check_positive)


def round_out(x,up):
    den=10**14
    return F(-((-x*den)//1) if up else (x*den)//1,den)


def log_base(x):
    """Atanh series on 1 <= x <= 2. Bound the remainder by a geometric sum."""
    assert 1 <= x <= 2
    z=(x-1)/(x+1)
    p=z
    total=F(0)
    for k in range(18):
        total+=2*p/(2*k+1)
        p*=z*z
    return total,total+2*p/(37*(1-z*z))


def log_interval(x):
    assert x > 0
    if x < 1:
        lo,hi=log_interval(1/x)
        return -hi,-lo
    n=0
    while x>2:
        x/=2
        n+=1
    a,b=log_base(x)
    l,h=log_base(F(2))
    return round_out(a+n*l,False),round_out(b+n*h,True)


def information_weights(left,right):
    # f_k(q) = (ln q)^2 * [ln(v/ln q)]^k, k=1,2.
    venga=log_interval(F(4))[1]
    def endpoint(q,k):
        if q in (1,4):
            return F(0)
        wlo,whi=log_interval(q)
        return whi**2*log_interval(venga/wlo)[1]**k
    values=[]
    for k in (2,1):
        # f'_k changes sign at ln(q*)=v*exp(-k/2).
        # The intervals follow from 2.71828 < e < 2.71829.
        e_lower=F("2.71828")
        vlow,vhigh=log_interval(F(4))
        if k==2:
            wlo,whi=vlow/F("2.71829"),vhigh/e_lower
            global_bound=(vhigh/e_lower)**2
        else:
            wlo,whi=vlow/F("1.64873"),vhigh/F("1.64872")
            global_bound=vhigh**2/(2*e_lower)
        base=max(endpoint(left,k),endpoint(right,k))
        if log_interval(left)[0]<=whi and log_interval(right)[1]>=wlo:
            base=max(base,global_bound)
        values.append(base)
    return values


def matrices(block,den):
    def unfold(key,n):
        a=scaled(eye(n),0)
        for i,k,z in block[key]:
            a[i][k]=F(z,den)
            a[k][i]=-a[i][k] if key=="skew" else a[i][k]
        return a
    a=unfold("skew",16)
    a=plus(a,scaled(kron(trlast(a),eye(2)),F(-1,2)))
    return a,unfold("Y",4)


def run():
    exp_term=F(1)
    exp_sum=F(1)
    for k in range(1,14):
        exp_term/=k
        exp_sum+=exp_term
    assert F("2.71828") < exp_sum < exp_sum+exp_term*F(15,196) < F("2.71829")
    assert F("1.64872")**2 < F("2.71828") < F("2.71829") < F("1.64873")**2
    path=Path(__file__).with_name("lag-cover.json")
    data=json.loads(path.read_text(encoding="utf8"))
    gauges={key:matrices(value,data["den"]) for key,value in data["gauges"].items()}
    jp,dp=choi(1)
    jm,dm=choi(-1)
    b=scaled(plus(dp,scaled(dm,-1)),F(2,3))
    c=scaled(plus(dp,dm),F(2,5))
    a=plus(scaled(plus(jp,jm),F(1,2)),scaled(b,F(-5,4)))
    last=F(1)
    max_weights=[F(0),F(0)]
    for block in data["intervals"]:
        lo,hi=F(block["lo"]),F(block["hi"])
        assert lo==last and lo<hi
        last=hi
        bound=F(block["upper_millionths"],10**6)
        for i,w in enumerate(information_weights(lo,hi)):
            max_weights[i]=max(max_weights[i],w*bound)
        for sign,name in ((1,"pos"),(-1,"neg")):
            tag,bump=block["g"][name]
            skew,y=gauges[tag]
            y=plus(y,scaled(eye(4),F(bump,data["den"])))
            check_positive(plus(scaled(eye(2),bound),scaled(trlast(y),-1)))
            vertices=[(lo,1/lo),(hi,1/hi),(2*lo*hi/(lo+hi),2/(lo+hi))]
            for q,r in vertices:
                co,si=(q+r)/2,sign*(q-r)/2
                j=plus(a,scaled(b,co),scaled(c,si))
                dj=plus(scaled(b,si),scaled(c,co))
                m=plus(scaled(dj,F(1,2)),skew)
                assert plus(m,transpose(m))==dj
                assert trlast(m)==scaled(eye(8),0)
                check_positive(j)
                h=scaled(multiply(multiply(m,inverse(j)),transpose(m)),4)
                check_positive(plus(kron(y,eye(2)),scaled(trlast(h),-1)))
    assert last==4
    assert max_weights[0] < F(".0368") and max_weights[1] < F(".119")
    for q,k,required in [(F(12,5),2,F(".03967")),(F(16,5),1,F(".13451"))]:
        t,s=(q+1/q)/32,-(q-1/q)/32
        prob=[F(1,2)+F(5,4)*t-s,F(1,2)-2*t+s,F(3,4)*t]
        tangent=[F(5,4)*s-t,-2*s+t,F(3,4)*s]
        fc=sum(a*a/p for a,p in zip(tangent,prob))
        wlo,whi=log_interval(q)
        vlow=log_interval(F(4))[0]
        lower=fc*wlo**2*log_interval(vlow/whi)[0]**k
        assert lower>required
        print("switch at q",q,"achieves at least",float(required),"in matching units")
    print(len(data["intervals"]),"intervals, two signs, three vertices per sign")
    print("all-delay upper bounds, per pair and per unit dimensionless dwell:",
          *(float(value) for value in max_weights))
    return max_weights


if __name__=="__main__":
    run()
