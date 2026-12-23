# A Sharp Welfare Bound for Competitive Information Disclosure

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25530422.svg)](https://doi.org/10.5281/zenodo.25530422)

Yuanhongde Wang · [ORCID](https://orcid.org/0009-0002-0915-1481)

[Six-page paper](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Formalization scope](FORMALIZATION.md) · [Verification](VERIFICATION.md)

**Version 1.0.0, independent preprint.** This work answers a question
from STOC 2026; it is not a conference publication or submission.

For independent qualities, sample one of the actual winners uniformly.
Two feasible refinements of a sender's signal turn the first-best
excess above a common cutoff into a charge to that sender's selection
probability. The resulting quantile inequality yields **1 + √2**. The
matching examples use one slot, heterogeneous priors and constant
utilities. The factor is a supremum; no finite maximizing instance is
asserted.

## Problem source

Banerjee, Munagala, Shen and Wang,
[The Price of Competitive Information Disclosure](https://doi.org/10.1145/3798129.3800840),
[STOC 2026 proceedings](https://acm-stoc.org/stoc2026/toc.html).
Numbering and text refer to the
[authors' accepted manuscript, arXiv:2504.10459v3](https://arxiv.org/abs/2504.10459v3),
not an independent comparison with the ACM typeset text.

[Section 6, printed p. 19, PDF p. 21](https://arxiv.org/pdf/2504.10459v3#page=21):
“The immediate question is to improve the constant factor in Theorem 5.1;
this will require new ideas.”

The question asks for an improvement, not expressly an exact constant.
[Theorem 5.1](https://arxiv.org/pdf/2504.10459v3#page=14) gives
11+5√5. The [model, §§2.1–2.3](https://arxiv.org/pdf/2504.10459v3#page=8)
allows any measurable signaling scheme, independent qualities in [0,1],
and continuous nonnegative weakly increasing selection utilities positive
for positive qualities. The principal chooses the k highest posterior
means with uniform shares at cutoff ties. The benchmark is the expected
sum of the k largest realized values.

## Result and limits

- For every 1 ≤ k ≤ N and every equilibrium, B ≤ (1+√2)W.
  This also bounds the ratio using the infimum over equilibria when
  the equilibrium set is nonempty and B>0. No value is assigned to 0/0.
- The factor is best possible **uniformly**. The lower family needs
  only k=1, with independent, nonidentically distributed qualities and
  constant selection utility. The witnesses use mixed and continuous laws.
- No sharpness assertion for fixed k>1 or identical priors. No claim
  of general equilibrium existence, finite-menu equivalence, noisy games,
  negative qualities or the other extensions in the source's Section 6.

## Reading and reproducing the result

- [Proof map](PROOF-MAP.md) explains the geometry and the one-scale lower family.
- [Review summary](REVIEW.md) identifies the mathematical checks and their limits.
- [Lean source](lean/Disclosure.lean) imports the nine proof modules.
  [The 79 declarations](lean/Audit.lean) have a matching
  [aggregate axiom report](verification/axioms.txt). The proof assistant
  checks conditional scalar results, **not** the full stochastic game.
- [Verification record](VERIFICATION.md) gives versions, exact regression
  outputs, repair history and both cold verification records. An independent
  clean replay and printed-signature review passed.
- The SHA256SUMS file covers all other files in this release.

AI assistance was used extensively for research, drafting, formalization
and checking. The mathematical reviews are internal checks, not external
peer review or endorsement by the source authors.
