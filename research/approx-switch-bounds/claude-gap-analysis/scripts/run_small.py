import sys; sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import comb_sdp as C, comb_sdp2 as C2, numpy as np, time, json
X4=[C.xschur(a) for a in [-1,1j]]; Z4=[C.zschur(b) for b in [-1,1j]]
fam=sys.argv[2]
if fam=="d2": pairs=[(a,b) for a in X4 for b in Z4]
else: pairs=[(a,b) for a in X4+Z4 for b in X4+Z4]
sched=sys.argv[1]; t0=time.time(); v,W,e=C2.solve(sched,pairs,return_errs=False)
print(json.dumps({"sched":sched,"fam":fam,"n":len(pairs),"val":v,"secs":round(time.time()-t0)}),flush=True)
