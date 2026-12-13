# Independent cold verification of competitive disclosure

13 December 2026. This internal review certifies the scoped scalar Lean result and checks its correspondence to the paper. It is not external peer review, nor an assertion that the entire stochastic game, signal kernels or equilibrium construction were checked in Lean.

## Identity

- Candidate archive SHA-256: 24605d519ceb13b3474118a89581eb6bdaac9e5edbd6ef62459e81cbabc7d8a8.
- Author evidence archive SHA-256: ee2ab9fa58a40cffd00c66276aaa01e2789b242b3be67b412189418efcc4ef24.
- Candidate SHA256SUMS: 839270b675e87fb5aefb130703a5c5c63a9ce6543849611bf2c423aba76c9be1; 27/27 payloads pass, no symlinks or project objects. All nine modules, root and Audit match repair-2 exactly. Compared to mathematical review v3, only the target of the power rewrite in Sharpness:21 and indentation in Witness:91–94 differ; theorem signatures did not change. The TeX reformats the same five-sender values and updates the verification-scope disclosure, without mathematical changes.
- Paper TeX 5840e6ce90f008efde1c414a76a517d8fa8c0748f9606acab45fbe1ecc48c715, PDF 93052e40c487e83f4a281103294fb64f54b4706e5ffe45f9b1bd5f68fe767087. This pass checked bytes and source differences, not a second typesetting/render pass.

## Reproduction

Fresh extraction, empty project build directory; only existing pinned dependencies were reused. Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Mathlib v4.33.1 commit 0df444a360eaa60ab8c11dca51a86af692955474. Direct serial `-j1 -DwarningAsError=true`. The RC1 verification commands reproduce the independent run with fresh output first on the search path. Neither Lake nor a standalone kernel-replay executable is claimed.

Python 3.12.16 -B on repaired sources: check_source.py 0.074 s, check.py 2.139 s, check_algebra.py 0.896 s all exit 0 and byte-match historical outputs; check.py and check_algebra.py also byte-match the packaged market and algebra texts. All six -O/-OO tests exited 1 with the exact required rejection message. Numerical regressions, not proofs.

| Slot | Stages, seconds (ordinary exits 0) | End |
|:--|:--|:--|
| A | source, market, algebra, six intended optimization rejections, Lean version; Area 17.341, Geometry 49.490, Envelope 43.876 | 140.758 s, time gate 69 |
| B | Marking 43.547, Aggregate 40.251, Law 32.315 | 122.182 s, time gate 69 |
| C | Lower 40.209, Sharpness 39.214, Witness 46.541 | 132.069 s, authorized endpoint 0 |
| D | Disclosure 37.676, Audit 32.694, Signatures 30.204 | 106.668 s, authorized endpoint 0 |

All nine modules and the root compiled without warnings; ten independent object digests match their first-build counterparts byte for byte. Each has a fresh build log. Aggregate Audit printed 79 different theorem names in exactly the supplied order; all 79 depend precisely on propext, Classical.choice, Quot.sound. The complete log matches the packaged axioms.txt byte for byte, SHA-256 35d1be39e0674c6ad7dda039d8879fc2dd7a1d18182fb7c20fcebb22670b9571. The 79 are not added to the first build's 79. The signature text SHA-256 is 598ca98989fc4d9a86db97665a8bc678946aca059f2cdfaba601b5db20785ab0.

## Signature inspection

All nine printed theorem types and all six printed records, inductives or definitions agree with FORMALIZATION.md and the delivered Lean source. The following points were explicitly checked against the full printout and source (including types elided by Lean's default pretty-printer).

* sharp_from_law concludes B ≤ (1+√2)W from Quantiles K, a Law K, finite agents, monotone averaging, Charged data, nonnegative k, the expected cutoff-plus-gains comparison, aggregate fee identity k E C, and W = k E id. Its caller does not supply the target welfare ratio. sharp_upper instead takes the two area primitives and corresponding mean increments.
* Quantiles specifies the two CDF brackets, increasing Q, Q(0)=0, reach and bounds. Law requires monotonicity on increasing tests, constants, left bracket and strict/closed upper-tail increments. Quantiles.slope uses 0≤y≤t≤1 and H(t)>0, yielding y−cut ≤ left(y) t/H(t). point_geometry outputs the square bound and the linear cap for every p∈[0,1].
* Cell.noGain asks for the upper test or the rational interior target with the dilution identity, not the final charge. Its other hypotheses include covariance, positive utility, and strict/weak CDF comparisons. Cell.charge concludes b(y−cut)≤win(x)C(x). Charged permits this active form and the zero-gain case with nonnegative cost. event_bridge assumes actual selection, top ranking, size, monotone event law with score-CDF identities and a sure-win inequality; it yields the strict and weak comparisons.
* global_base assumes the lower- and middle-segment opponent bounds to derive the affine majorant; it does not instantiate the opponents. Family sets n=j+1, r=t^j, A=t^(j+1), nL=1, parameter ranges, shift, base and regular probabilities, floor mean and welfare identities. Family.best is 1−(1−b)(1−p)^n(1−f). necessary_sharp derives 1+√2 ≤ C from a cofinal scalar supply with best ≤ C W. gap_witness assumes only 0≤C<1+√2 and concludes existence of n>1 and Family n (√2−1) with C W < best.
* In particular neither stochastic-model existence nor a best-response predicate is smuggled in as a checked conclusion. The equilibrium realization, probability-space and posterior arguments, admissible measurable deviations, tie details, and infimum over existing equilibria remain in the paper. The sharpness claim is uniform across markets, using a heterogeneous one-slot family; not a claim for each fixed k>1 or for identical priors.

**Verdict: PASS** for RC1's independent direct cold build, source and rational checks, standard axioms, printed-scope crosswalk and the reviewed mathematics. The public release updates the verification record and metadata without changing the checked Lean, Python or manuscript files. It does not make a claim about publication status, originality priority or external endorsement.

