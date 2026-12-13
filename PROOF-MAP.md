# Proof map and review traps

This map explains the scalar argument. See [Verification](VERIFICATION.md) for the exact check record.

## Upper interface

A sender's score x is its posterior mean. Let b be the conditional mass of
qualities above the cutoff a, y their conditional mean, and hi, lo the
conditional **unnormalized** utility totals. The score-zero and empty-upper
events may be placed in Charged.empty. Active records require x>0, b>0,
b*y≤x≤y≤1, positive total utility and b*(hi+lo)≤hi. A common utility bound
z above the lower group and below the upper group implies the last inequality
by split_covariance. There is no assumption that utility is proportional to
the quality.

Cell.noGain covers exactly (i) marking the upper group and (ii) the countable
list of fixed rational z strictly between x and y, with the unique specified
low-group coin b(y-z)/(b(y-z)+(z-x)). Its payoff bound is the utility-weighted
marked payoff alone. No assumption quantifies over an independent continuum
of coin biases. In the stochastic game the hypothesis follows by implementing
the proposed mark on precisely the Borel region where it would gain, preserving
the old reported score elsewhere, and dropping the nonnegative unmarked payoff.
This localization and the common full-measure set for countably many tests
are paper steps. For the total pointwise interface, representatives may be
changed to zero-charge, zero-cost records on exceptional null sets.

Cell.mark strips the utility weights. Cell.dilute verifies Bayesian balance
and derives b*y*w(z)≤z*w(x). Cell.rational_limit takes a right limit of
the scalar inequality with a fixed lower bound H(t) for w(z) when z>t;
there is no continuity assumption on w. Cell.threshold covers all positive-H
thresholds t≥x. For y≤t use the strict left CDF. If H(y−)=H(t), the desired
bound y−a≤H(y−)t/H(t) is simply y−a≤t; there is no fictitious intermediate
quantile. If the CDF values are distinct, Quantiles.right_limit works even
for H(y−)=0. Cell.charge takes the infimum only after the threshold bound,
with zero winning probability handled separately.

The order-statistic implication sure_event concerns an actual selected
member below a threshold, not an independent draw of a rival. It applies
after deleting ANY owner, even the selected index. event_bridge lifts
this pathwise implication to both CDF comparisons. Its sure-selection
input is the correct probability against this owner's **unconditional**
opponent law, justified by independence. The event probability functional
can use outer probability to be monotone on all sets. Never substitute
H(y) for H(y−) at a tie.

In sharp_from_law the fee identity concerns the actual random winner:
sum_i E[C(X_i) w_i(X_i)] = k E[C(Y)]. Similarly W=k E[Y]. The generic
sender averages need be monotone only; the ordinary averages of bounded
measurable tests extend for example by clipped upper integrals, allowing
distinct laws by sender. The benchmark input is B≤k a+sum_i E[(V_i-a)+],
with its pointwise finite-set inequality provided as realized_excess.

## Two independent area routes

For a monotone f on [0,1], area means a primitive F satisfying
(y−x)f(x)≤F(y)−F(x)≤(y−x)f(y). In Area.lean the supremum of all left
rectangle sums is such a primitive. In vanish_error, a bound
0≤g(y)−g(x)+(y−x)(R(y)−R(x)) on every subinterval implies the same with
coefficient n+1 on the g increment, by halving intervals if that increment
is negative. Archimedeanity proves monotonicity of g. This supplies both
uniqueness of increments and integration of an affine minorant of the
form c g(s)+a s+b≤2 f(s), c≥0.

Law.lean gives a more direct route from winner expectations. For a
nondecreasing test f, let D(a)=E[min(f(Y),f(a))]. If a≤b, pointwise the
difference of those capped tests is between (f(b)−f(a)) times the indicator
of Y≥b and the same increment times the indicator of Y>a. Consequently

    (1−H(b−))(f(b)−f(a)) ≤ D(b)−D(a) ≤ (1−H(a))(f(b)−f(a)).

Substitute a=Q(x), b=Q(y). The inverse brackets give H(a)≥x and H(b−)≤y.
Hence D(Q(p))−(1−p)f(Q(p)) is a primitive of f∘Q. Its net increment is
E[f(Y)] since Q(0)=0 by convention and H(Q(1))=1. This handles mass points
and support gaps without a randomized probability integral transform.
Use f=identity and f=C to obtain the exact score and fee means.

## Geometry without a minimizer

For 0≤p≤s≤1, the ray bound Q(p)−s m(p)≤Q(s)−s m(s) follows by testing
each admissible threshold t≥Q(p) with H(t)>0. If t≥Q(s), compare both
quantiles and use m(s)≤t/H(t). Otherwise H(t)<s, so s t/H(t)≥Q(p).
Now take the infimum; at s=0 no division is necessary.

Let d=Q(p)−p m(p), h=m(p), U=area(m), W0=area(Q), and E=2 W0−U.
For h>0 set q=Q(p)/h. The endpoint ray gives q≤1, and d≤(1−p)h≤U.
On any [l,r] the covariance line with midpoint c=(l+r)/2 is

    2s m(s) ≥ 2c m(s)+2m(c)s−2c m(c).

On [p,q] the ray adds 2(Q(p)−s h). Its integrated bonus is (q−p)d.
Once on [0,1], and again on [0,p] plus [p,1], obtain respectively

    E ≥ (q−p)d,     E ≥ (q−p)d+(1−p)(h−U).

For h≤U the first suffices. For h≥U use (q−p)d≤(1−p)U in the second.
Both give d²≤U E. The zero-slope case has d=0. A square at d=(sqrt(2)−1)U
gives U+d≤(1+sqrt(2))W0. Take a supremum only at the end. Neither a
threshold minimizer nor a maximum vertical gap is assumed.

## Lower route without two limits

Set n=j+1≥2, r=t^j, A=t^(j+1), L=1/n, c=Lr, ell=L(r−A)/(1−A),
d=c−L(c−ell), f=(c+d)/2, b=(c−ell)/(1−ell), p=L(1−A)/n. The benchmark
formula B=1−(1−b)(1−p)^n(1−f) and welfare formula
W=L(n+(n−1)rA)/(2n−1) are scalar definitions here. Their connection to the
game must be independently checked against the lower construction in the
[paper, §5](paper/paper.pdf#page=4).

The tangent inequality n(r−A)≤1−A gives ell≤L². For S=np+b+f we obtain
L(1+r)−3L²/2≤S≤3L. Adding one independent success probability at a time
proves the algebraic Bonferroni bound B≥S−S²/2. Thus

    B ≥ L(1+r−6L),          2W ≤ L(1+r²+L).

If B≤CW then 2(1+r)−C(1+r²)≤(12+C)/n. For r=sqrt(2)−1 and any
0≤C<1+sqrt(2), choose n larger than (12+C)/(2(1+r)−C(1+r²)).
An unbounded sequence of admissible j is obtained by doubling the exponent
and taking another square root of t. No convergence of fractional powers,
asymptotic series or density of rational parameters is required.

The lower-family chord proof uses the reparametrization s=L u^j with
t≤u≤1. The chord defect D_j=(1−t^(j+1))u^j−(1−t^j)u^(j+1)−t^j+t^(j+1)
satisfies D_0=0 and
D_(j+1)=tu D_j+(1−t)(1−u)(u^(j+1)−t^(j+1))≥0. The floor interpolation
covers s≤c, the chord covers [c,L], and probability ≤1 covers s≥L.
This is a bound for all posterior means, not only observed signals;
verifying the assumed opponent-CDF formulas from independent actual
signals is outside the scalar formalization.
