"""Rational checks for the lean-core-v1 proof route. No solver, floats or compilation."""
from fractions import Fraction as R
from itertools import combinations_with_replacement as cwr
from collections import Counter
if not __debug__:
    raise SystemExit("Assertions are required; rerun without -O or -OO.")
Z=R(0);O=R(1);c=Counter()
grid=tuple(R(i,5) for i in range(6))
def envelope(xs):
    n=len(xs); b=Counter(xs)
    rows=[]; old=Z
    for x,m in sorted(b.items()):
        new=old+R(m,n)
        a=min(y/R(sum(u<=y for u in xs),n) for y in b if y>=x)
        rows.append((old,new,x,a));old=new
    def at(p):
        if p==0:return Z,rows[0][-1]
        return next((x,a) for l,r,x,a in rows if l<p<=r)
    def mass(p,i):
        return sum((min(p,r)-l)*row[i] for row in rows
                   for l,r in [row[:2]] if p>l)
    probes={Z,O}|{p for l,r,_,_ in rows for p in [r,(l+r)/2]}
    for p in tuple(probes):
        x,h=at(p)
        if h>0: probes.add(x/h)
    W=mass(O,2); U=mass(O,3)
    pts={p:(*at(p),mass(p,2),mass(p,3)) for p in probes}
    c['laws']+=1
    for p,(x,h,Fp,Gp) in pts.items():
        # Capped expectation primitive, at and between atoms, for f(x)=x
        # and for the generally discontinuous monotone fee f(x)=C(x).
        assert sum((v-u)*min(y,x) for u,v,y,g in rows)-(1-p)*x==Fp
        assert sum((v-u)*min(g,h) for u,v,y,g in rows)-(1-p)*h==Gp
        assert sum(v-u for u,v,y,g in rows if y<x)<=p<=sum(v-u for u,v,y,g in rows if y<=x)
        c['capped_primitive']+=2
        d=x-p*h
        assert Z<=d<=U and d*d<=U*(2*W-U)
        assert U+d<=W or (U+d-W)**2<=2*W*W
        if h==0:c['zero_slope']+=1
        else:
            q=x/h
            assert p<=q<=1 and h*(q-p)==d
            assert (q-p)*d<=2*W-U
            assert (q-p)*d+(1-p)*(h-U)<=2*W-U
            assert (1+p)*(U-Gp)+(q-p)*d<=2*(W-Fp)
            if h>U and d>0:c['positive_compensation']+=1
            c['raised_area']+=1
        for s,(y,g,Fs,Gs) in pts.items():
            if s<p:continue
            assert x-s*h<=y-s*g
            assert (s-p)*x<=Fs-Fp<=(s-p)*y
            assert (s-p)*h<=Gs-Gp<=(s-p)*g
            assert (p+s)*(Gs-Gp)<=2*(Fs-Fp)
            z=(p+s)/2
            u,m=at(z)
            assert 2*z*h+2*m*p-2*z*m<=2*p*h
            assert 2*z*g+2*m*s-2*z*m<=2*s*g
            c['ray_and_segment']+=1
    a=max(x-l*h for l,r,x,h in rows)
    # At a discontinuity the actual point at the left endpoint need not maximize.
    if all(at(p)[0]-p*at(p)[1]<a for p in probes):c['nonattained_sample_gap']+=1
    for t in grid:
        H=R(sum(x<=t for x in xs),n)
        if H==0:continue
        for y in grid:
            if y>t:continue
            h=R(sum(x<y for x in xs),n)
            assert (y-a)*H<=h*t
            if h==H and y<t:c['strictly_flat']+=1
            if h==0:c['zero_left']+=1
for size in range(1,6):
    for xs in cwr(grid,size):envelope(xs)
def deficit(j,t,u):
    return (1-t**(j+1))*u**j-(1-t**j)*u**(j+1)-(t**j-t**(j+1))
for j in range(0,18):
    for t,u in cwr(grid,2):
        assert deficit(j+1,t,u)==t*u*deficit(j,t,u)+(1-t)*(1-u)*(u**(j+1)-t**(j+1))
        assert deficit(j,t,u)>=0 and (j+1)*(t**j-t**(j+1))<=1-t**(j+1)
        c['power_recurrence']+=1
for n in [*range(2,21),33,65]:
    for t in sorted({R(i,11) for i in range(1,11)}|{1-R(1,n*n),R(10*n,10*n+9)}):
        r=t**(n-1);A=t**n;L=O/n
        e=L*(r-A)/(1-A);b=(L*r-e)/(1-e);p=L*(1-A)/n
        f=L*r-L*(L*r-e)/2
        B=1-(1-b)*(1-p)**n*(1-f)
        W=L*(n+(n-1)*r*A)/(2*n-1)
        S=n*p+b+f
        assert Z<=e<=L*L and e<L*r<L<1 and Z<=min(b,p,f)<=max(b,p,f)<=L
        assert 1-(1-p)**n>=n*p-(n*p)**2/2
        assert 1-(1-b)*(1-p)**n>=n*p+b-(n*p+b)**2/2
        assert B>=S-S**2/2
        assert L*(1+r)-3*L**2/2<=S<=3*L
        assert B>=L*(1+r-6*L) and 2*W<=L*(1+r*r+L)
        assert 2*(1+r)*W-B*(1+r*r)<=L*(12*W+B)
        assert (B-W)**2<=2*W*W
        c['one_scale_markets']+=1
assert min(c.values())>0
print('Exact rational checks:',dict(c))
print('Finite tests only; no assertion of Nash equilibrium, general-law validity or Lean acceptance.')
