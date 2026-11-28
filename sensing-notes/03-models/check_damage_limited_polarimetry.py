"""Check the loss gauge, feedback receiver, photon decision and local limits."""

from math import cos, pi, sin, sqrt

import numpy as np


def dag(a):
    return a.conj().T


def defect(t):
    values, vecs = np.linalg.eigh(np.eye(t.shape[1])-dag(t)@t)
    assert np.min(values) > 0
    return (vecs*np.sqrt(values))@dag(vecs)


def feedback(a, t):
    d_in, d_out = defect(a), defect(dag(a))
    return -a + d_out@t@np.linalg.solve(np.eye(len(a))-dag(a)@t, d_in)


def gauge(t0, t1):
    d0, d1 = defect(t0), defect(t1)
    m = np.linalg.solve(d0, np.eye(len(t0))-dag(t0)@t1)@np.linalg.inv(d1)
    left, sv, right = np.linalg.svd(m)
    assert sv[-1] >= 1-1e-11
    return m, left@right, float(sv[0]-1)


def random_matrix(rng, dim):
    return rng.normal(size=(dim,dim))+1j*rng.normal(size=(dim,dim))


def vector(rng, length):
    raw = rng.normal(size=length)+1j*rng.normal(size=length)
    return raw/np.linalg.norm(raw)


def tensor_power(a, n):
    power = np.ones((1,1), dtype=complex)
    for _ in range(n):
        power = np.kron(power,a)
    return power


def test_matrices(rng, dimension):
    eye = np.eye(dimension)
    mats = [random_matrix(rng, dimension) for _ in range(2)]
    t0,t1 = [a*rng.uniform(.2,.95)/np.linalg.norm(a, 2) for a in mats]
    d0,d1 = defect(t0),defect(t1)
    m,u,kappa = gauge(t0,t1)
    q = dag(t0)@t1 + d0@u@d1
    assert np.linalg.norm(q,2) < 1+1e-11
    assert np.max(np.abs(eye-q-d0@(m-u)@d1)) < 1e-11
    assert abs(np.linalg.norm(m-u,2)-kappa) < 1e-11
    delta = t1-t0
    weighted = np.linalg.solve(defect(dag(t0)),delta)@np.linalg.inv(d1)
    assert np.allclose(dag(m)@m-eye,dag(weighted)@weighted)
    coupler = np.block([[-t0,defect(dag(t0))],[d0,dag(t0)]])
    assert np.max(np.abs(dag(coupler)@coupler-np.eye(2*dimension))) < 1e-11
    assert np.linalg.norm(feedback(t0,t0)) < 1e-11
    s1 = feedback(t0,t1)
    inv = np.linalg.inv(m)
    assert np.allclose(eye-dag(s1)@s1,dag(inv)@inv)
    s = np.linalg.norm(s1,2)
    r = s/(1+sqrt(1-s*s))
    assert abs((s-r)/(1-s*r)-r) < 2e-11
    assert np.isclose(2*r*r/(1-r*r),kappa)
    for false, hit in ((0,1),(.1,.9),(.02,.75)):
        affinity = sqrt(false*hit)+sqrt((1-false)*(1-hit))
        e = (1-affinity)/((1-affinity)+(1+affinity)*r*r)
        z = 1-e+e*r*r
        arms = [np.array([sqrt(1-e),sign*r*sqrt(e)])/sqrt(z) for sign in (-1,1)]
        assert abs(arms[0]@arms[1]-affinity) < 1e-11
        assert np.isclose((1-z)/z,(1-affinity)/kappa)
        assert np.isclose(z,kappa/(kappa+1-affinity))
        q_target = z/3
        assert np.isclose((q_target/z)*(1-z),q_target*(1-affinity)/kappa)
    # Verify the visit inequality on arbitrary tensor vectors (the physical
    # symmetric photon sector is a subspace). Include a two-level memory.
    n = 3 if dimension <= 3 else 2
    qn = tensor_power(q,n)
    left, right = vector(rng,2*len(qn)), vector(rng,2*len(qn))
    change = abs(np.vdot(left,np.kron(np.eye(2),np.eye(len(qn))-qn)@right))
    doses = []
    for d,v in ((d0,left),(d1,right)):
        op = sum(np.kron(np.kron(tensor_power(eye,k),d@d),tensor_power(eye,n-1-k))
                 for k in range(n))
        doses.append(np.vdot(v,np.kron(np.eye(2),op)@v).real)
    assert change <= kappa*sqrt(doses[0]*doses[1])+1e-11
    # On the intact specimen branch, loss on any one tensor slot is damage.
    survivor_maps = [np.kron(np.eye(2),tensor_power(t,n)) for t in (t0,t1)]
    survivors = [survivor_maps[0]@left,survivor_maps[1]@right]
    damage = [1-np.vdot(v,v).real for v in survivors]
    drift = abs(np.vdot(left,right)-np.vdot(*survivors))
    assert drift <= (1+kappa)*sqrt(damage[0]*damage[1])+1e-11
    prefixes = []
    for t,d in ((t0,d0),(t1,d1)):
        factors = [np.kron(np.kron(tensor_power(t,j),d),tensor_power(eye,n-1-j))
                   for j in range(n)]
        intact = tensor_power(t,n)
        assert np.allclose(sum(dag(f)@f for f in factors),np.eye(len(qn))-dag(intact)@intact)
        prefixes.append(factors)
    split = sum(dag(a)@np.kron(np.kron(tensor_power(eye,j),m),tensor_power(eye,n-1-j))@b
                for j,(a,b) in enumerate(zip(*prefixes)))
    assert np.allclose(split,np.eye(len(qn))-tensor_power(dag(t0)@t1,n))
    # The feedback derivative is independently tested on complex perturbations.
    dt = random_matrix(rng, dimension)/dimension
    step = 1e-6
    slope = (feedback(t0,t0+step*dt)-feedback(t0,t0-step*dt))/(2*step)
    predicted = np.linalg.solve(defect(dag(t0)),dt)@np.linalg.inv(d0)
    assert np.max(np.abs(slope-predicted)) < 1e-8


def film(a,b,angle):
    rot = np.array([[cos(angle),-sin(angle)],[sin(angle),cos(angle)]])
    return rot@np.diag([a,b])@rot.T


def parasitic(xi, power, phase):
    delta = 2*sqrt(xi*power)*sin(phase)
    kappa = np.hypot(1,delta/(1-xi*power))-1
    return ((1-power)/(1-xi*power))*.4/kappa


if __name__ == "__main__":
    rng = np.random.default_rng(4741)
    for dim in (1,2,3,4):
        for _ in range(10):
            test_matrices(rng,dim)
    print("40 complex response pairs passed feedback, Fock, gauge and derivative checks.")
    b, angle = .60, pi/24
    for a,expected in ((.95,6.27722),(.99,1.17082),(.995,.64109)):
        t0,t1 = film(a,b,-angle),film(a,b,angle)
        kappa = gauge(t0,t1)[2]
        form = np.hypot(1,(a-b)*sin(2*angle)/sqrt((1-a*a)*(1-b*b)))-1
        assert abs(form-kappa) < 1e-11 and abs(.4/kappa-expected) < 1e-5
        print(f"Axes +/-7.5 degrees, a={a}: minimum worst-case absorption {.4/kappa:.9f}")
    extra = [parasitic(x,.90,pi/18) for x in (1,.98,.90)]
    assert np.allclose(extra,[.16372,.17479,.22755],atol=5e-6)
    print("Sample dose with downstream throughput 1, .98, .90:",
          ", ".join(f"{x:.8f}" for x in extra))
    kappa = gauge(film(.95,.60,-angle),film(.95,.60,angle))[2]
    print("Decision before first damage (error-free and 90% conditional accuracy):",
          f"{kappa/(1+kappa):.8f}, {kappa/(.4+kappa):.8f}")
    attenuations = [.01,.001,.0001]
    same_axis, tilted_axis = film(1,.6,0), film(1,.6,angle)
    divergent = [gauge(sqrt(1-loss)*same_axis,sqrt(1-loss)*tilted_axis)[2]
                 for loss in attenuations]
    common = [gauge(sqrt(1-loss)*same_axis,sqrt(1-loss)*film(1,.20,0))[2]
              for loss in attenuations]
    strict_kappa = gauge(np.array([[.6]]),np.array([[.2]]))[2]
    assert divergent[2] > 3*divergent[1] > 9*divergent[0]
    assert abs(common[-1]-strict_kappa) < 1e-4
    print("Verified unequal and common transparent-axis limits.")
