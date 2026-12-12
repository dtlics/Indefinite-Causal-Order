import sys; sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import comb_sdp as C, comb_sdp2 as C2, numpy as np, time, json
fam=[C.xschur(a) for a in [1,-1,1j,-1j,0]]+[C.zschur(b) for b in [-1,1j,-1j,0]]
if len(sys.argv)>2 and sys.argv[2]=="ad":
    H=np.array([[1,1],[1,-1]])/np.sqrt(2); fam+= [C.ampdamp(1.0),C.ampdamp(1.0,H)]
pairs=[(a,b) for a in fam for b in fam]
sched=sys.argv[1]; t0=time.time(); v,W,e=C2.solve(sched,pairs,return_errs=False)
print(json.dumps({"sched":sched,"fam":"symD2"+("+AD" if len(sys.argv)>2 else ""),"n":len(pairs),"val":v,"secs":round(time.time()-t0)}),flush=True)
