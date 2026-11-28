"""Verify the matched colored-noise model by enumerating its physical histories."""
from itertools import product
from math import comb,exp,cos,sin,pi
import numpy as np

X=np.array([[0.,1],[1,0]])
Y=np.array([[0.,-1j],[1j,0]])
Z=np.diag([1.,-1])
I=np.eye(2)
rng=np.random.default_rng(87)


def pulse(u,generator):
    return cos(u)*I-1j*sin(u)*generator


def axes(t):
    return X*cos(t)+Z*sin(t), Z*cos(t)-X*sin(t)


def histories(r):
    return [(s,t,(1+r*s*t)/4) for s,t in product((-1,1),repeat=2)]


def switch_check(t,la,lb,g,h,p):
    a0,b0=axes(0.)
    a1,b1=axes(t)
    rho=(I-p*Y)/2
    ra,rb=exp(-la*t),exp(-lb*t)
    observed=[]
    for quantum in (False,True):
        L=0.
        for x,xp,px in histories(ra if quantum else ra*cos(t)):
            for z,zp,pz in histories(rb if quantum else rb*cos(t)):
                if quantum:
                    w=pulse(h*zp,b1)@pulse(g*x,a0)
                    v=pulse(g*xp,a1)@pulse(h*z,b0)
                    phase=np.trace(w@rho@v.conj().T).real
                else:
                    phase=cos(g*(x-xp)+h*(zp-z))
                L+=px*pz*phase
        observed.append((1-L)/2)
    actual=observed[1]-observed[0]
    expected=ra*rb*(1+cos(t)**2)*sin(g)**2*sin(h)**2/2
    return abs(actual-expected), observed


def echo_check(t,la,g,h,p):
    a0,_=axes(0.)
    a1,_=axes(t)
    _,bm=axes(t/2)
    rho=(I-p*Y)/2
    ra=exp(-la*t)
    vals=[]
    for quantum in (False,True):
        L=0
        for x,xp,px in histories(ra if quantum else ra*cos(t)):
            for z in (-1,1):
                if quantum:
                    w=pulse(-g*xp/2,a1)@pulse(h*z,bm)@pulse(g*x/2,a0)
                    v=pulse(g*xp/2,a1)@pulse(h*z,bm)@pulse(-g*x/2,a0)
                    phase=np.trace(w@rho@v.conj().T).real
                else:
                    phase=cos(g*(x-xp))
                L+=px*phase/2
        vals.append((1-L)/2)
    return abs((vals[1]-vals[0])-ra*cos(t/2)**2*sin(g)**2*sin(h)**2), vals


def kernel(t,la,lb,p,ket,bra,quantum):
    """A or B at most once, on the two slots; arbitrary branch-dependent strengths."""
    rho=(I-p*Y)/2
    at=(axes(0.),axes(t))
    ra,rb=exp(-la*t),exp(-lb*t)
    q=0j
    for x,xp,px in histories(ra if quantum else ra*cos(t)):
        for z,zp,pz in histories(rb if quantum else rb*cos(t)):
            signs=((x,z),(xp,zp))
            def run(path):
                w=I if quantum else 1
                for time,k,u in path:
                    s=signs[time][k]
                    w=pulse(u*s,at[time][k])@w if quantum else np.exp(-1j*u*s)*w
                return w
            w,v=run(ket),run(bra)
            overlap=np.trace(w@rho@v.conj().T) if quantum else w*np.conj(v)
            q+=px*pz*overlap
    return q


def clock_check():
    f=np.array([1.,1.,-1.,-1.])
    err=0.
    for la,t in product((1.,1.4,3.),(.013,.1,.7,2.3)):
        gen=((la+1)*np.roll(np.eye(4),1,axis=1)+(la-1)*np.roll(np.eye(4),-1,axis=1))/2-la*np.eye(4)
        w,v=np.linalg.eig(gen)
        transfer=v@np.diag(np.exp(w*t))@np.linalg.inv(v)
        err=max(err,abs(f@transfer@f/4-np.exp(-la*t)*np.cos(t)))
    return err


def main():
    err_clock=clock_check()
    err_sw=err_echo=err_routes=err_mandatory=0.
    for _ in range(10):
        t,la,lb,g,h,p=rng.uniform(.01,2),rng.uniform(1,3),rng.uniform(1,3),rng.uniform(0,pi),rng.uniform(0,pi),rng.uniform(0,1)
        err_sw=max(err_sw,switch_check(t,la,lb,g,h,p)[0])
        err_echo=max(err_echo,echo_check(t,la,g,h,p)[0])
        # Every pair of allowable routes in a fixed A then B ordering.
        paths=[[],[(0,0)],[(1,0)],[(0,1)],[(1,1)],[(0,0),(1,1)]]
        for u,v in product(paths,repeat=2):
            a=[(i,j,rng.normal()) for i,j in u]
            b=[(i,j,rng.normal()) for i,j in v]
            err_routes=max(err_routes,abs(kernel(t,la,lb,0.,a,b,True)-kernel(t,la,lb,0.,a,b,False)))
            if len(a)==len(b)==2:
                err_mandatory=max(err_mandatory,abs(kernel(t,la,lb,p,a,b,True)-kernel(t,la,lb,p,a,b,False)))
    errs=[err_clock,err_sw,err_echo,err_routes,err_mandatory]
    assert max(errs)<1e-12
    print("Clock, switch, echo, tracial routing, polarized mandatory routes errors",errs)
    p=.05
    for n in (296,297):
        tv=sum(comb(n,k)*abs(.5**n-((1+p)/2)**k*((1-p)/2)**(n-k)) for k in range(n+1))/2
        assert (tv>=1/3)==(n>=297)
        print(f"T={n}, binomial trace-distance bound={tv:.8f}")
    for g in (pi/4,pi/2):
        _,p= switch_check(.1,1,1,g,g,.05)
        _,e= echo_check(.1,1,g,g,.05)
        d=p[1]-p[0]
        print(f"g=h={g:.6f}: pC={p[0]:.8f} pQ={p[1]:.8f} Psw={(1+d)/2:.8f} Pecho={(1+e[1]-e[0])/2:.8f} Psw(v=.9,eta=.8)={(1+.72*d)/2:.8f}")
        R=exp(-.1)*cos(.1)
        bound=sin(min(pi,np.sqrt(4*g*g*(1-R)))/2)**2
        assert p[0]<=bound
        if g==pi/2:
            two_sign_bound=1-R
            assert p[0]<=two_sign_bound
            print(f"Classical arbitrary amplitudes <= {bound:.8f}, matched binary amplitudes <= {two_sign_bound:.8f}, worst-case equal-prior successes >= {(1+p[1]-bound)/2:.8f} and {(1+p[1]-two_sign_bound)/2:.8f}")


if __name__=="__main__":
    main()
