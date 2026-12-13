# Mathematical review summary

This is a summary of two independent internal checks, not external peer
review. Both used the [authors' accepted manuscript](https://arxiv.org/abs/2504.10459v3)
for the source model and numbering. The ACM typeset text was not
independently compared.

## Original mathematical argument

An adversarial review of the sharp bound found no substantive defect.
It checked that the benchmark is the expected realized top-k sum, not
an ex ante relaxation. The same opponent law is used before and after
a unilateral deviation. A uniformly sampled winner comes from the actual
selected set. At a tie the valid bound uses the strict CDF H(y−), not
H(y). If H(y−)=H(t)>0 the claimed right side in (6) equals t, so no
intermediate quantile is needed.

The review checked all three senders' roles in the lower example against
arbitrary alternative signals. Tying the pooled base at c gives a regular
sender probability r/2, not r. The base's payoff is bounded on the entire
hull of its posterior means by a single affine line, and the floor cannot
force even a tie with positive probability. These are paper arguments.
The five-sender example was also checked by exact arithmetic.

## Differential review of the mathematical manuscript

A second check compared the revised proof with the earlier argument.
It found no substantive defect in the changed reasoning:

1. In (8), the original score can be represented by a measurable
   Radon–Nikodym derivative. Marking only on the Borel improvement set
   and testing countably many rational targets avoids pointwise
   optimization at singleton signals of probability zero.
2. In (11), the supporting line follows by testing each positive-CDF
   threshold. The branch below Q(s) forces the tested expression to be
   nonpositive. No minimizer is assumed. In (12), the interval midpoint
   bound survives jumps, and the tail term compensates for h>U.
3. The kernel (13) is a convex mixture of probability measures for every
   quality, including zero-prior types. Mixing the two actual Bernoulli
   types yields the stated score law and conditional first moment.
4. In (16), the single-scale estimate uses losses of at most 3L²/2 and
   9L²/2. The displayed strict size threshold and the cofinal sequence
   n=2ʲ+1 give a witness for every smaller nonnegative factor.

The reviewed mathematical text is unchanged in this release except
for typesetting the same five-sender rational values as a display.
The verification disclosure was updated separately. The two subsequent
Lean edits affect proof syntax only: one power rewrite is qualified and
a record literal is indented. Neither changed theorem statements, the
probability assumptions or the manuscript mathematics.

The result is sharp **uniformly**, not for each fixed k>1 or for i.i.d.
priors. Neither review certified executable proofs. The separate
[verification record](VERIFICATION.md) describes exactly what ran, including the independent replay and signature crosswalk.
