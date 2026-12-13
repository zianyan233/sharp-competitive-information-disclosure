"""Rational regression tests for the sharp-disclosure proof.

No external libraries, numerical optimization or floating-point arithmetic.
An exhaustive finite grid is not a verification over arbitrary Borel laws.
Run python3 -B check.py without -O.
"""
if not __debug__:
    raise SystemExit("Assertions are required; rerun without -O or -OO.")

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement as cwr, product
from functools import lru_cache

def avg(xs):
    return sum(xs,Q(0))/len(xs)

@lru_cache(None)
def envelope(law):
    # law is an increasing tuple (score, mass), no zero masses.
    assert sum(v for s,v in law)==1
    h=Q(0); rows=[]
    for score,mass in law:
        old=h; h+=mass; rows.append((old,h,score))
    M=Q(1)
    cells=[]
    for l,r,x in reversed(rows):
        M=min(M,x/r)
        cells.append((l,r,x,M))
    cells.reverse()
    # For Q=x on (l,r], m=min_future Q(q)/q is constant there.
    a=max(x-l*m for l,r,x,m in cells)
    U=sum(m*(r-l) for l,r,x,m in cells)
    W=sum(x*(r-l) for l,r,x,m in cells)
    twice_pm=sum(m*(r*r-l*l) for l,r,x,m in cells)
    twice_D=2*W-twice_pm
    J=twice_pm-U
    assert J>=0 and twice_D>=0 and 0<=a<=U
    if U==0:assert a==W==0
    else:
        assert 2*U*W>=U*U+a*a
        # Compare (a+U)/W to 1+sqrt(2) by rational squaring.
        assert a+U<=W or (a+U-W)**2<=2*W*W
    for j,(l,r,x,m) in enumerate(cells):
        assert m==min(t/R for _,R,t,_ in cells[j:])
        for p in (l,(l+r)/2,r):
            # l is the right limit of the cell above l, not Q(l).
            gap=x-p*m
            assert 0<=gap<=m*(1-p)<=U
            assert twice_D*m>=gap*gap
            assert J>=(1-p)*(m-U)
            assert (twice_D+J)*U>=gap*gap
    return a,U,W,tuple(cells)

def geometry():
    counts=Counter()
    grid=[Q(i,6) for i in range(7)]
    aux=[Q(i,12) for i in range(13)]
    for size in range(1,7):
        for values in cwr(grid,size):
            law=tuple((t,Q(n,size)) for t,n in sorted(Counter(values).items()))
            a,U,W,cells=envelope(law)
            counts['empirical_laws']+=1
            if not U: counts['zero_laws']+=1
            H={s:sum((v for t,v in law if t<=s),Q(0)) for s in aux}
            left={s:sum((v for t,v in law if t<s),Q(0)) for s in aux}
            for t in aux:
                if not H[t]:continue
                for y in aux:
                    if y>t:continue
                    assert (y-a)*H[t]<=left[y]*t
                    counts['slope_tests']+=1
                    if H[t]==left[y]:counts['flat_cdf']+=1
                    if not left[y]:counts['zero_left_endpoint']+=1
    # Continuous extremal quantile max(c,Lp): exact integrals and square.
    for d in range(2,25):
        for v in range(1,d):
            r=Q(v,d);L=Q(1,d);c=L*r
            U=L;W=r*c+L*(1-r*r)/2
            assert 2*U*W==U*U+c*c
            assert (U+c-W)**2<=2*W*W
            counts['continuous_geometry_equalities']+=1
    print('Quantile geometry',dict(counts))

def random_winner():
    c=Counter()
    points=(Q(0),Q(1,2),Q(1))
    probes=tuple(Q(i,4) for i in range(5))
    choices=list(cwr(points,2))
    for n in range(1,5):
        for laws in cwr(choices,n):
            scenarios=list(product(*laws))
            D=len(scenarios)
            for k in range(1,n+1):
                counts=Counter(); cut=Counter()
                scores=Counter();winmass=defaultdict(Q)
                for xs in scenarios:
                    top=sorted(xs,reverse=True)[:k]
                    counts.update(top);cut[top[-1]]+=1
                    m=top[-1];ties=xs.count(m);left=k-sum(s>m for s in xs)
                    if left<ties:c['split_tie_profiles']+=1
                    for i,x in enumerate(xs):
                        scores[i,x]+=1
                        winmass[i,x]+=int(x>m)+(Q(left,ties) if x==m else Q(0))
                law=tuple((t,Q(v,D*k)) for t,v in sorted(counts.items()))
                a,U,W,cells=envelope(law)
                assert sum(x*wt for (_,x),wt in winmass.items())==D*k*W
                def C(x):
                    return min([Q(1)]+[s/r for l,r,s,m in cells if s>=x]+
                               [x/H if (H:=sum((v for t,v in law if t<=x),Q(0))) else Q(1)])
                assert sum(C(x)*wt for (_,x),wt in winmass.items())==D*k*U
                c['markets_with_k']+=1
                for i in range(n):
                    others=list(product(*(laws[:i]+laws[i+1:])))
                    for y in probes:
                        Hlt=sum((w for t,w in law if t<y),Q(0))
                        Hle=sum((w for t,w in law if t<=y),Q(0))
                        Mlt=Q(sum(v for s,v in cut.items() if s<y),D)
                        sure=Q(0);win=Q(0)
                        for row in others:
                            g=sum(s>y for s in row);e=row.count(y)
                            sure+=int(g+e<k)
                            win+=min(Q(1),max(Q(0),Q(k-g,e+1)))
                        sure/=len(others);win/=len(others)
                        assert Hlt<=Mlt<=sure<=win
                        if scores[i,y]:assert winmass[i,y]==scores[i,y]*win
                        if Hle>win:c['weak_cdf_counterchecks']+=1
                        c['sender_threshold_tests']+=1
    print('Winner and individual score probabilities',dict(c))

def marking():
    counts=Counter()
    priors=list(cwr([Q(i,4) for i in range(5)],5))
    for values in priors:
        x=avg(values)
        for a in [Q(i,8) for i in range(8)]:
            high=[v for v in values if v>a]
            if not high:continue
            b=Q(len(high),len(values));y=avg(high)
            assert x>0 and y>=x and y>a
            assert avg([max(v-a,Q(0)) for v in values])==b*(y-a)
            marks=[(Q(0),y)]
            for z in [Q(i,12) for i in range(1,12)]:
                if not x<z<y:continue
                theta=b*(y-z)/(b*(y-z)+z-x)
                assert 0<theta<1
                marks.append((theta,z))
                if z<=a:counts['dilution_with_z_le_a']+=1
            for theta,z in marks:
                probabilities=[Q(1) if v>a else theta for v in values]
                p=avg(probabilities)
                assert p*z==avg([v*h for v,h in zip(values,probabilities)])>=b*y
                counts['conditional_mark_tests']+=1
                for u in (lambda v:Q(1),lambda v:v,lambda v:v*v,lambda v:1+3*v**3):
                    old=avg([u(v) for v in values])
                    gain=avg([u(v)*h for v,h in zip(values,probabilities)])
                    assert gain>=old*p and old>0
                    counts['utility_covariances']+=1
    print('Local kernel identities',dict(counts))

def lower():
    c=Counter()
    # For s=L*u^(n-1) in [c0,L], (s/L)^(n/(n-1))=u^n, exactly.
    for n in (2,3,4,7,11,23):
        for t in (Q(1,3),Q(1,2),Q(2,3),Q(7,8),Q(19,20)):
            r=t**(n-1);A=t**n
            for L in (Q(1,100),Q(1,5),Q(3,4)):
                c0=L*r;ell=L*(r-A)/(1-A)
                d=c0-L*(c0-ell)
                p=L*(1-A)/n;b=(c0-ell)/(1-ell)
                assert 0<ell<d<c0<L<1 and 0<p<1 and 0<b<1
                assert b+(1-b)*ell==c0 and (c0-ell)/(L-ell)==A
                assert n*p/L+A==1
                for j in range(21):
                    q=Q(j,20);u=t+(1-t)*q
                    s=L*u**(n-1)
                    assert u**n<=(s-ell)/(L-ell)
                    low=ell+(c0-ell)*q
                    assert A*max(Q(0),(low-d)/(c0-d))<=(low-ell)/(L-ell)
                    c['affine_majorant_checks']+=2
                W=L*(n+(n-1)*r*A)/(2*n-1)
                # Integrating the second moment of the regular score law
                # against the regular sender's win function s/L.
                assert W==c0*A+n*L*(1-t**(2*n-1))/(2*n-1)
                B=1-(1-b)*(1-p)**n*(1-(d+c0)/2)
                assert (B-W)**2<=2*W**2 and B>=W
                if (n,t,L)==(3,Q(2,3),Q(1,100)):
                    assert (c0,ell,d,p,b)==(Q(1,225),Q(1,475),Q(21,4750),Q(19,8100),Q(5,2133))
                    assert W==Q(793,121500) and B/W==Q(4380359752716473,2080824020437500)>Q(421,200)
                    print('Five senders: B, W, ratio',B,W,B/W)
                c['rational_parameter_markets']+=1
    # A second certificate, without materializing enormous rational powers.
    # For a specific n,t,L use the union lower bound (sum minus pairwise
    # intersections) on n regular successes, one base success and a surrogate
    # independent Bernoulli event with the mean floor value.
    for n in (20,100,500):
        t=Q(10*n,10*n+9);r=t**(n-1);A=r*t;L=Q(1,10**5)
        c0=L*r;ell=L*(r-A)/(1-A);d=c0-L*(c0-ell)
        p=L*(1-A)/n;b=(c0-ell)/(1-ell);f=(d+c0)/2
        lowerB=n*p+b+f-Q(n*(n-1),2)*p*p-n*p*(b+f)-b*f
        W=L*(n+(n-1)*r*A)/(2*n-1)
        if n==500:assert lowerB>Q(241,100)*W
        c['Bonferroni_large_instances']+=1
    print('Lower family',dict(c))
if __name__=='__main__':
    geometry()
    random_winner()
    marking()
    lower()
