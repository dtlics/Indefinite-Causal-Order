"""Compare full one-photon router matrices with the analytic tolerance formulas."""
import numpy as np

def device(d,j,f,delta,x,S):
    ids=[0,j+1]
    result=np.eye(d+2,dtype=complex)
    left=np.diag([1,np.exp(1j*f*delta*x)])
    right=np.diag([1,np.exp(1j*(1-f)*delta*x)])
    result[np.ix_(ids,ids)]=left@S@right
    return result

def check(d,f,delta,S):
    a,b,c,e=S.ravel()
    eta=abs(c)**2
    s,t,w=np.sin(f*delta),np.sin((1-f)*delta),np.sin(delta)
    A=eta*s*s; B=eta*t*t+(1-eta)*w*w
    lam=(A+B/d+np.sqrt((A-B/d)**2+4*abs(c.conj()*e*s*w)**2/d))/2
    H=eta**2*np.sin((1-2*f)*delta)**2+eta*abs(a*s+e*t)**2
    claim=np.array([eta*(2-eta)*s*s,(B+eta*(1-eta)*s*s)/d])
    theta=-.27
    hub=np.eye(d+2)[:,0]
    inert=np.eye(d+2)[:,-1]
    side=np.eye(d+2)[:,1]
    outcomes=np.zeros(2); sw=0.
    R=np.zeros((d+2,d+2),complex)
    for j in range(d):
        p=device(d,j,f,delta,1,S);m=device(d,j,f,delta,-1,S)
        Q=(p-m)/(2j)
        R+=Q.conj().T@Q/d
        for x,T in [(1,p),(-1,m)]:
            for y,U in [(1,p),(-1,m)]:
                weight=(1+theta*x*y)/(4*d)
                difference=U@T@hub-T@U@hub
                sw+=weight*np.vdot(difference,difference).real/4
                for k,probe in enumerate((hub,side)):
                    state=(probe+inert)/np.sqrt(2)
                    overlap=np.vdot(T@state,U@state)
                    outcomes[k]+=weight*(1-abs(overlap)**2)/2
    assert np.allclose(outcomes,(1-theta)*claim/4,atol=1e-13)
    assert abs(sw-(1-theta)*H/2)<1e-13
    assert abs(np.linalg.eigvalsh(R)[-1]-lam)<1e-13
    assert lam<=A+B/d+1e-12
    return H,lam

if __name__=='__main__':
    rng=np.random.default_rng(908)
    for _ in range(100):
        d=int(rng.integers(1,20))
        f,delta=rng.random(),rng.uniform(-np.pi,np.pi)
        z=rng.normal(size=(2,2))+1j*rng.normal(size=(2,2))
        S=np.linalg.qr(z)[0]
        check(d,f,delta,S)
    # Compute the two resource-matched FIs at theta=0 for the text example.
    d=64;f=.1;delta=np.pi/2
    H=np.sin((1-2*f)*delta)**2
    M=max(np.sin(f*delta)**2,np.sin((1-f)*delta)**2/d)
    print(f"100 random partial transfers verified. Full swap: switch {H/(2-H):.9f}, ordinary <= {4*M:.9f}, ratio >= {H/(2-H)/(4*M):.6f}.")
