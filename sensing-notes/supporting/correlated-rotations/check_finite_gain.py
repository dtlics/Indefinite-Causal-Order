"""Single-pair covariance certificate with two independent amplitude controls."""
from fractions import Fraction as F
from pathlib import Path
import json
from check_covariance import (choi,eye,scaled,plus,transpose,kron,multiply,
                              trlast,inverse,check_positive)
from check_gain import gaussian_box,tiling,integral,positive_integer


def verify():
    data=json.loads(Path(__file__).with_name("single-cover.json").read_text(encoding="utf8"))
    den=data["den"]
    tiling(data["cells"],F(1,2))
    def unpack(entries,n,skew):
        x=scaled(eye(n),0)
        for i,j,k in entries:
            x[i][j]=F(k,den)
            x[j][i]=-x[i][j] if skew else x[i][j]
        return x
    gauges={k:(unpack(w["skew"],16,True),unpack(w["Y"],4,False)) for k,w in data["gauges"].items()}
    _,dp=choi(1)
    _,dm=choi(-1)
    d=scaled(plus(dp,scaled(dm,-1)),F(32,3))
    k=scaled(plus(dp,dm),F(32,5))
    absolute=scaled(multiply(k,k),F(3,2))
    v=(1,0,0,1)
    p=[[i*j for j in v] for i in v]
    q=scaled(plus(scaled(eye(4),2),scaled(p,-1)),F(1,3))
    pp,qp,pq=kron(p,p),kron(q,p),kron(p,q)
    z=plus(d,scaled(pp,-1),qp,pq)
    bmax=F(0)
    for cell in data["cells"]:
        bound=F(cell["upper"],10**6)
        bmax=max(bmax,bound)
        co,lo,hi,dt,ds=gaussian_box(tuple(map(F,cell["box"])))
        base=plus(*(scaled(m,a) for m,a in zip((pp,qp,pq,z),co)),scaled(absolute,-(hi-lo)/2))
        for name,sgn in (("pos",1),("neg",-1)):
            j=plus(base,scaled(k,sgn*(lo+hi)/2))
            check_positive(j)
            ji,jd=integral(inverse(j))
            tag,bump=cell["g"][name]
            skew,y=gauges[tag]
            y=plus(y,scaled(eye(4),F(bump,den)))
            check_positive(plus(scaled(eye(2),bound),scaled(trlast(y),-1)))
            yi,yd=integral(kron(y,eye(2)))
            for t in dt:
                for s in ds:
                    tangent=plus(scaled(d,sgn*t),scaled(k,s))
                    m=plus(scaled(tangent,F(1,2)),skew)
                    assert plus(m,transpose(m))==tangent
                    mi,md=integral(m)
                    h=trlast(multiply(multiply(mi,ji),transpose(mi)))
                    positive_integer(plus(scaled(yi,jd*md**2),scaled(h,-4*yd)))
    assert bmax<=F(".116484")<F(88,256)**2
    print(len(data["cells"]),"cells certify the single-pair ordinary bound",float(bmax))


if __name__=="__main__":
    verify()
