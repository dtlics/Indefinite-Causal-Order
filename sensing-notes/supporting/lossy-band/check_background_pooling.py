"""Fixed-budget methods for locating one lossy band with parity subset queries."""
from decimal import Decimal, ROUND_CEILING, getcontext
from functools import lru_cache

getcontext().prec = 48
D = Decimal
ONE = D(1)
HALF = D(".5")
BRIGHTNESS = (ONE.exp()+(-ONE).exp())/2-HALF
R = 1/(1+2*BRIGHTNESS*D(".005"))
S = 1/(1+2*BRIGHTNESS*D(".025"))
V = D(".9")
ETA = D(".8")


def ceil(x):
    return int(x.to_integral_value(rounding=ROUND_CEILING))


def bernoulli_kl(p,q):
    return p*(p/q).ln()+(1-p)*((1-p)/(1-q)).ln()


@lru_cache(maxsize=None)
def row(m):
    dark0 = (1-V*R**m)/2
    dark1 = (1-V*S*R**(m-1))/2
    d = ETA*bernoulli_kl(dark0,dark1)
    h = 1-ETA+ETA*((dark0*dark1).sqrt()+((1-dark0)*(1-dark1)).sqrt())
    return d,h


def converse(k,delta,nonadaptive=False):
    # The chi-square bound excludes the remaining sizes once its tail decreases.
    peak, size = D(0),0
    for m in range(1,k+1):
        denominator = 1-V**2*(R if nonadaptive else S)**2
        upper = m*ETA*V**2*(R-S)**2*R**(2*(m-1))/denominator
        if m>1 and (m+1)*R**2<=m and upper<peak:
            break
        if nonadaptive:
            p = (1-V*R**m)/2
            q = (1-V*S*R**(m-1))/2
            candidate = m*ETA*bernoulli_kl(q,p)
        else:
            candidate = m*row(m)[0]
        if candidate>peak:
            peak,size = candidate,m
    if nonadaptive:
        information = D(k).ln()+delta*delta.ln()+(1-delta)*(1-delta).ln()-delta*D(k-1).ln()
    else:
        information = bernoulli_kl(1/D(k),1-delta)
    return ceil(k*information/peak),size


def tournament(k,b,delta):
    """Deterministic total sample count, uniform worst-location error <= delta."""
    groups = (k+b-1)//b
    group_delta = delta if b==1 else delta/2
    inner_delta = delta if groups==1 else delta/2
    h = row(b)[1]
    layer = 1
    rounds = 0
    while groups>1:
        per = ceil((D(2)**(layer-1)/group_delta).ln()/(-2*h.ln()))
        rounds += 2*(groups//2)*per
        groups = (groups+1)//2
        layer += 1
    if b==1:
        return rounds
    def code_cost(ell):
        disagreement=D(2*ell*(b-ell))/(b*(b-1))
        overlap=1-disagreement*(1-row(ell)[1])
        return ceil((D(b-1)/inner_delta).ln()/(-overlap.ln()))
    return rounds+min(code_cost(ell) for ell in range(1,b))


if __name__=="__main__":
    print(f"Post-squeezing brightness {BRIGHTNESS:.12f}, r={R:.12f}, s={S:.12f}.")
    for k in (128,1024,4096):
        lower,peak = converse(k,D(".1"))
        fixed_masks,_ = converse(k,D(".1"),True)
        # Searching these feasible block widths suffices for an achievable upper bound.
        upper,chosen = min((tournament(k,b,D(".1")),b) for b in range(1,min(k,64)+1))
        assert lower<=upper and peak==27
        print(f"K={k:4}: adaptive lower {lower:,} (peak width {peak}), "
              f"upper {upper:,} (tournament width {chosen}), nonadaptive lower {fixed_masks:,}.")
    endpoint=lambda loss: 1/((1-loss)*4+loss*(1+2*BRIGHTNESS))
    print(f"Coherent-address terminal parity biases {endpoint(D('.005')):.9f}, {endpoint(D('.025')):.9f}.")
