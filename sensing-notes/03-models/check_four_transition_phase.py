"""Check the two-color four-state resonance interferometer using only Python 3."""

import cmath
import math


def close(a,b,tol=2e-11):
    assert abs(a-b)<tol*max(1,abs(a),abs(b)),(a,b)


def edge_action(state,family,angles):
    out = [0j]*4
    for i,amp in enumerate(state):
        x,y = divmod(i,2)
        if family == 'A':
            bit,other,target = x,y,i^2
        else:
            bit,other,target = y,x,i^1
        out[target] += amp*cmath.exp(1j*(1-2*bit)*angles[other])
    return out


def kick(state,family,angles,area):
    rotated = edge_action(state,family,angles)
    return [math.cos(area)*v-1j*math.sin(area)*u for v,u in zip(state,rotated)]


def inner(a,b):
    return sum(x.conjugate()*y for x,y in zip(a,b))


def shifted(vec,t):
    return [x+t for x in vec]


def check_switch_and_echo():
    initial = [1.,0.,0.,0.]
    for al,be in (([.4,-.7],[.9,.1]), ([.2,.2],[-.5,-.5]), ([-.3,1.1],[.72,-2.7])):
        flux = al[0]+be[1]-al[1]-be[0]
        for g in (.19,math.pi/6,math.pi/2):
            for h in (.27,math.pi/3,math.pi/2):
                ab = kick(kick(initial,'A',al,g),'B',be,h)
                ba = kick(kick(initial,'B',be,h),'A',al,g)
                usable = (math.sin(g)*math.sin(h))**2
                for i in range(3):
                    close(ab[i],ba[i])
                close(ab[3],ba[3]*cmath.exp(1j*flux))
                close(abs(ab[3])**2,usable)
                close(inner(ba,ab),1-usable+usable*cmath.exp(1j*flux))
                for phase in (0.,math.pi/2,math.pi,-.65):
                    measured = kick(kick(kick(initial,'A',al,g/2),'B',be,h),'A',shifted(al,phase),g/2)
                    close(abs(measured[3])**2,usable*(1+math.cos(flux-phase))/2)
        state = initial
        for fam,angles in (('A',al),('B',be),('A',al),('B',be)):
            state = kick(state,fam,angles,math.pi/2)
        close(state[0],cmath.exp(1j*flux))
        # Material Ramsey comparator, including a calibrated double-bit relabeling.
        state = kick([1/math.sqrt(2),1/math.sqrt(2),0.,0.],'A',al,math.pi/2)
        state[0],state[3] = state[3],state[0]
        state = kick(state,'B',be,math.pi/2)
        close(state[3]/state[1],cmath.exp(1j*flux))
        # Identical arbitrary scalar drift on both families cancels for full transfers.
        for early,late in ((.37,-.58),(.93,1.7)):
            ab = kick(kick(initial,'A',shifted(al,early),math.pi/2),'B',shifted(be,late),math.pi/2)
            ba = kick(kick(initial,'B',shifted(be,early),math.pi/2),'A',shifted(al,late),math.pi/2)
            close(inner(ba,ab),cmath.exp(1j*flux))


def fixed_order(state,order,al,be):
    # Revisit each color with independent controlled phases and interleaved diagonal actions.
    for fam in order:
        base = al if fam=='A' else be
        for idx,area in enumerate((.33,-.47,.61)):
            state = kick(state,fam,shifted(base,.16*idx),area)
            state = [x*cmath.exp(.21j*(i+1)*(idx+1)) for i,x in enumerate(state)]
    return state


def check_fixed_order():
    al0,be0 = (0.,0.),(0.,0.)
    al,be = (.17,.44),(-.39,.71)
    for i in range(4):
        x0,y0 = divmod(i,2)
        initial = [float(i==j) for j in range(4)]
        for order in ('AB','BA'):
            base = fixed_order(initial,order,al0,be0)
            field = fixed_order(initial,order,al,be)
            for j,(m0,m1) in enumerate(zip(base,field)):
                x,y=divmod(j,2)
                phi = ((x-x0)*al[y0]+(y-y0)*be[x] if order=='AB'
                       else (y-y0)*be[x0]+(x-x0)*al[y])
                close(m1,m0*cmath.exp(1j*phi))
            # Independent phase origins erase distinct endpoint coherences.
            rho=[[0j]*4 for _ in range(4)]
            for r in range(3):
                for s in range(3):
                    data=fixed_order(initial,order,shifted(al,2*math.pi*r/3),shifted(be,2*math.pi*s/3))
                    for j in range(4):
                        for k in range(4):
                            rho[j][k] += data[j]*data[k].conjugate()/9
            for j in range(4):
                for k in range(4):
                    close(rho[j][k],abs(base[j])**2 if j==k else 0.)


def check_concurrent():
    # Exponentiate the four-state Hamiltonian by its power series.
    for flux in (0.,.13,math.pi/6,math.pi/2,math.pi,-4.1):
        al = (.31,.31)
        be = (.97,.97+flux)
        total = [1.,0.,0.,0.]
        term = total.copy()
        for k in range(1,50):
            a,b = edge_action(term,'A',al),edge_action(term,'B',be)
            term = [-1j*math.pi*(u+v)/(2*k) for u,v in zip(a,b)]
            total = [u+v for u,v in zip(total,term)]
        p = (math.cos(math.pi*math.cos(flux/4))-math.cos(math.pi*math.sin(flux/4)))**2/4
        close(abs(total[3])**2,p)
        if flux in (0.,math.pi):
            close(p,float(flux==0))
        if flux==math.pi/6:
            a,b = math.pi*math.cos(flux/4),math.pi*math.sin(flux/4)
            delta = math.cos(a)-math.cos(b)
            derivative = (delta*math.pi/8)*(math.sin(a)*math.sin(flux/4)+math.sin(b)*math.cos(flux/4))
            close(derivative**2/(p*(1-p)),1.2030485638423714)


if __name__ == '__main__':
    check_switch_and_echo()
    check_fixed_order()
    check_concurrent()
    visibility = .995
    success = (1+visibility**20*math.sin(20*math.pi/40))/2
    close(success,.9523052401373088)
    print(f'Loop phase, fixed-order process, equal-area echo, concurrent and material-reference checks passed. Success {success:.8%}.')
