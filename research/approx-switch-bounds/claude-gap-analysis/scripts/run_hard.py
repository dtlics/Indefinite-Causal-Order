import sys; sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import comb_sdp as C, comb_sdp2 as C2, numpy as np, time, json
H=np.array([[1,1],[1,-1]])/np.sqrt(2); S=np.diag([1,1j])
names=["AD(z)","AD(x)","AD(y,0.5)","RotY90","RotX90","RotZ90","Id","rand1","rand2","rand3","XS(i)","ZS(i)","XS(-1)","ZS(-1)","Zdeph","Xdeph"]
rng=np.random.default_rng(1)
gen=[C.ampdamp(1.0),C.ampdamp(1.0,H),C.ampdamp(0.5,H@S),C.rot(C.Y,np.pi/2),C.rot(C.X,np.pi/2),C.rot(C.Z,np.pi/2),[C.I2]]+[C.randchan(rng) for _ in range(3)]
gen+=[C.xschur(1j),C.zschur(1j),C.xschur(-1),C.zschur(-1),C.zschur(0),C.xschur(0)]
pairs=[(gen[i],gen[j],names[i],names[j]) for i in range(len(gen)) for j in range(len(gen))]
sched=sys.argv[1]
t0=time.time(); v,W,errs=C2.solve(sched,[(a,b) for a,b,_,_ in pairs])
order=np.argsort(errs)[::-1]
print(json.dumps({"sched":sched,"val":v,"secs":round(time.time()-t0),"top":[(pairs[k][2],pairs[k][3],round(errs[k],4)) for k in order[:15]]}),flush=True)
