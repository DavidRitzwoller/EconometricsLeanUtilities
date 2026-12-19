# Conditional Gaussian transfer

For measurable real statistics X and Y and measurable information Z, write D(X) for the supremum over real thresholds of the conditional CDF error against the standard Gaussian. For each fixed positive δ we prove almost surely

    D(X) ≤ D(Y) + P(|X − Y| > δ | Z) + δ / √(2π).

The comparison uses conditional expectation of event indicators, with a countable intersection over rational thresholds for X. For each rational q the argument evaluates Y at q ± δ, with no rationality requirement on δ. Right continuity recovers the all-real supremum. Integrating the maximum Gaussian density bounds the shifted CDF increments.

On varying probability and information spaces, ordinary convergence of X − Y to zero in probability and D(Y) → 0 in probability imply D(X) → 0 in probability. Markov and iterated expectation control the conditional tail for each fixed δ. No independence between the perturbation, leading term and information is needed.

The scaled corollary takes measurable X and Y with X − Y = R / s almost surely on s > 0. It requires P(s ≤ 0) → 0 and P(δs < |R|) → 0 for every positive δ. These are outer-measure bounds where events are not measurable. The proof uses δ = ε/2 in the good-event inclusion. Fallback values are unrestricted subject to measurability. The leading approximation remains an input.

## Original evidence

Original ELU development following the conditional smoothing argument in Bilinear, revision 4, lines 2517–2601. The [registry](../../registry/results.json) lists the original seven theorems. [A shifted normal](../../examples/ConditionalTransfer.lean) checks application with a deterministic vanishing perturbation. Development checks cover the three modules and consumer example. The source and proofs were reviewed by the implementing agent. No paper-specific CLT or human approval is claimed.

## Closed intervals and conditional coverage

[GaussianInterval](../../ELU/Probability/GaussianInterval.lean) proves reflection of the standard normal CDF and existence of a positive critical value at each interior two-sided level. For a radius t ≥ 0, the probability of the closed interval [−t,t] differs from 2Φ(t) − 1 by at most twice the Kolmogorov distance. Approaching −t from below keeps any atom at that endpoint inside the interval. This also covers t = 0.

[ConditionalInterval](../../ELU/Probability/ConditionalInterval.lean) evaluates the conditional probability at a measurable radius T(Z) using the joint integrand in the conditional distribution formula. Suppose that off an event F the test event A lies between the symmetric intervals for X with radii (1 − δ)T(Z) and (1 + δ)T(Z), where 0 < δ ≤ 1/2. Then almost surely

    |P(A | Z) − (2Φ(T(Z)) − 1)| ≤ 2D(X) + P(F | Z) + 4δ.

[ConditionalCoverage](../../ELU/Probability/ConditionalCoverage.lean) gives convergence of the left side to zero in probability when D(X) vanishes in probability and each fixed δ admits exceptional events of vanishing probability. No boundedness of the radii or independence of F is needed. A separate pullback theorem permits auxiliary simulation randomness while preserving the original conditioning information.

The argument follows the interval comparison in Bilinear, revision 4, lines 2851–2925. The [example](../../examples/ConditionalTransfer.lean) uses shifted normal observations and arbitrary deterministic nonnegative radii. The three modules and example were checked with warnings rejected. The implementing agent reviewed the statements. Independent review remains pending.
