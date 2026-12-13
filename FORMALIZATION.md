# What the Lean proofs establish

Theorem 1 in the [paper](paper/paper.pdf) is a statement about a stochastic
game. Its probability-model arguments are on paper. The Lean results
establish the scalar conclusions from explicit data; they do not assert
construction of arbitrary signal spaces, kernels or equilibria. Declarations
below are in the Disclosure namespace; file names refer to lean/Disclosure/.

**Numbering.** The comment above sharp_upper in Aggregate.lean says
“Aggregate (8)” using the earlier numbering. In the present paper the
individual charge is (7), its marked-payoff hypothesis is (8) and the
aggregate estimate is (9). The checked sources have not been modified to
change that comment.

## Paper to source

1. **§1 and §2, (1)–(3).** The model, ex ante kernel choice, product
   laws, calibration, actual winner sampling and the two mean identities
   are probability arguments in the paper. Disclosure.sure_event in
   Aggregate.lean proves the finite
   pathwise count implication for any owner. Disclosure.event_bridge lifts
   it to the strict and weak CDF bounds conditional on the event law, actual
   selected index and sure-selection inequality. It is a supporting lemma,
   not invoked to manufacture the win functions in the final theorem.
   Neither H(y) ≤ w_i(y) nor independence of Y from the profile is assumed.

2. **§2, (4)–(6).** Envelope.lean takes a Quantiles record with the pointwise
   CDF bounds and inverse brackets of a genuine winner law. It defines
   C by sInf over positive-H thresholds, m = C ∘ Q and cut by sSup of
   the gaps. Quantiles.quantile_inf also identifies the quantile formula
   for p>0 under monotonicity of H. Quantiles.slope treats H(y−)=H(t)
   separately before invoking right_limit. The convention is Q(0)=0
   and m(0)=C(0), with no quotient at zero.

3. **§3, (7)–(9).** Marking.lean takes one active Cell with conditional
   masses and utility totals. Upper-group expectation hi and lower-group
   expectation lo are unnormalized. Cell.noGain is exactly the marked-payoff
   inequality (8), restricted to the upper test and the specified rational
   target with the formula for its dilution coin. It does not assume (7).
   Cell.mark, first, dilute, rational_limit, threshold and charge then remove
   the utility weights, pass to arbitrary thresholds and prove (7).
   The support facts, covariance sign and pointwise no-gain tests must be
   justified as in the paper; split_covariance supplies the algebra when
   given cutoff bounds for the two groups. The active domain has x,b>0.
   Charged.empty admits zero excess and any nonnegative cost on all
   remaining scores, including replacements on a common exceptional set.

   Measurable Radon–Nikodym versions, kernel composition, the improving
   Borel region, positivity on x>0, and countable removal of exceptional
   sets are not formalized. The paper establishes these without a
   regular conditional distribution on the arbitrary old signal space.
   The charged representatives may be set to zero off a common conull
   set. They do not require pointwise optimality at singleton null signals.

4. **§3 aggregation and §4, (9)–(12).** Disclosure.realized_excess is the
   realized finite-set benchmark inequality. Its expected version is an
   input to sharp_upper. Area.lean constructs an elementary primitive
   from left rectangles, proves uniqueness of increments and an affine
   comparison by bisection. Quantiles.ray derives the supporting
   line without attainment. Geometry.lean proves midpoint_line, raised_area,
   compensation, point_geometry and sharp_scalar. Quantiles.area_bound then
   takes the actual supremum of the gaps. The paper writes the covariance
   integral J explicitly. The source instead combines its whole and split
   midpoint estimates with the triangle and uses the same compensation.

   Law.lean uses an alternative to the ordinary pushforward argument:
   D(a) = E[min(f(Y),f(a))]. For a≤b the increment D(b)−D(a) lies between
   (1−H(b−)) and (1−H(a)) times f(b)−f(a). Consequently
   D(Q(p))−(1−p)f(Q(p)) is a primitive for f ∘ Q. Law.area and Law.mean
   prove the increment and endpoint identities from monotonicity, constants,
   the upper inverse bracket for the left CDF, and two indicator-addition
   rules. These hold for actual expectation on nondecreasing tests; its
   extension outside that class is irrelevant.

   Final target: **Disclosure.sharp_from_law**. In addition to the scalar
   records above, the caller supplies the expected first-best bound and
   the fee and score identities for the actual winner:
   B ≤ k a + sum_i E[gain_i], sum_i E[cost_i] = k E[C(Y)], W = k E[Y].
   Here gain_i is the conditional positive excess and cost_i is w_i C.
   The caller does not supply the area inequality or a quantile integral.
   The total monotone sender averages can be realized by clipped upper
   expectation, agreeing with ordinary expectation on the bounded measurable
   test functions used. The interface is not a formalization of arbitrary
   product probability spaces. Passing to the infimum over a nonempty
   equilibrium set and excluding 0/0 remain paper arguments.

5. **§5, (13) and Lemma 5.** The total regular kernel, pooling kernel,
   truthful floor, calibration, independent realization and all actual
   opponent CDFs are paper constructions. Lower.lean provides power_chord,
   base_majorant, floor_majorant and global_base. The latter takes the
   two opponent-CDF bounds, not a proof that the constructed market
   has those laws. affine_certificate packages the expectation argument
   given its affine line identity. The regular sender's tie at c, the
   floor's strict almost-sure support after any deviation, and the Nash
   conclusion for all signal schemes are not Lean claims.

6. **§5, (14)–(16).** The benchmark and welfare identities follow from
   the probability model on paper. In Sharpness.lean they define scalar
   data: Family.best uses (15); Family.welfare is (14) cross-multiplied.
   Family.p, b and f are the paper's pi, beta and floor mean.
   Family uses L=1/n; the general-L family and the five-sender example
   are paper results. The source proves the tangent and Bonferroni
   estimates, the finite inequalities (16), and the necessary ratio
   for a cofinal supply. Witness.lean constructs the parameters by iterated
   square roots. **Disclosure.gap_witness** is an unconditional scalar
   existential statement for every nonnegative R < 1+√2, not existence
   of a formal equilibrium object. For the bridge back to the article,
   n>1 forces j=n−1≥1, r=√2−1 and t^j=r with 0≤t≤1 force 0<t<1,
   and all denominators in the record are then positive. The equations
   recover the paper's exact family. There is no claim of fixed-k>1 or
   identical-prior sharpness.
