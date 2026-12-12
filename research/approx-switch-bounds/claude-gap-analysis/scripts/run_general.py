import sys; sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import comb_sdp as C, numpy as np, time, json
sched=sys.argv[1]; fam=sys.argv[2]
pts=[0j,1,-1,1j,-1j]
d2=[(C.xschur(a),C.zschur(b)) for a in pts for b in pts]
rng=np.random.default_rng(1)
H=np.array([[1,1],[1,-1]])/np.sqrt(2); S=np.diag([1,1j]); Xm=C.X; Ym=C.Y; Zm=C.Z
gen=[C.ampdamp(1.0),C.ampdamp(1.0,H),C.ampdamp(0.5,H@S),C.rot(Ym,np.pi/2),C.rot(Xm,np.pi/2),C.rot(Zm,np.pi/2),[C.I2]]+[C.randchan(rng) for _ in range(3)]
if fam=="d2": pairs=d2
elif fam=="gen": pairs=[(A,B) for A in gen for B in gen]
else: pairs=d2+[(A,B) for A in gen for B in gen]
t0=time.time(); v,_=C.solve(sched,pairs)
print(json.dumps({"sched":sched,"fam":fam,"n":len(pairs),"val":float(v),"secs":round(time.time()-t0)}),flush=True)
