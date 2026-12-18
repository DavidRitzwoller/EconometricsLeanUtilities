# Conditional Gaussian transfer

For measurable real statistics X and Y and measurable information Z, write D(X) for the supremum over real thresholds of the conditional CDF error against the standard Gaussian. For each fixed positive δ we prove almost surely

    D(X) ≤ D(Y) + P(|X − Y| > δ | Z) + δ / √(2π).

The comparison uses conditional expectation of event indicators, with a countable intersection over rational thresholds for X. For each rational q the argument evaluates Y at q ± δ, with no rationality requirement on δ. Right continuity recovers the all-real supremum. Integrating the maximum Gaussian density bounds the shifted CDF increments.

On varying probability and information spaces, ordinary convergence of X − Y to zero in probability and D(Y) → 0 in probability imply D(X) → 0 in probability. Markov and iterated expectation control the conditional tail for each fixed δ. No independence between the perturbation, leading term and information is needed.

The scaled corollary takes measurable X and Y with X − Y = R / s almost surely on s > 0. It requires P(s ≤ 0) → 0 and P(δs < |R|) → 0 for every positive δ. These are outer-measure bounds where events are not measurable. The proof uses δ = ε/2 in the good-event inclusion. Fallback values are unrestricted subject to measurability. The leading approximation remains an input.

## Evidence

Original ELU development following the conditional smoothing argument in Bilinear, revision 4, lines 2517–2601. The [registry](../../registry/results.json) lists all seven theorems. [A shifted normal](../../examples/ConditionalTransfer.lean) checks application with a deterministic vanishing perturbation. Development checks cover the three modules and consumer example. The source and proofs were reviewed by the implementing agent. No paper-specific CLT or human approval is claimed.
