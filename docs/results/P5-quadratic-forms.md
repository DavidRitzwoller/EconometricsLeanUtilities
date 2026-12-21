# Quadratic forms

[Gaussian moments and quadratic forms](topics/gaussian-moments.md) · [`quadraticValue_exp_tail`](../../ELU/Probability/QuadraticTail.lean)

For a finite family of independent measurable centered real observations with common second moment v and square-integrable squares, let Q = Σᵢⱼ Aᵢⱼ Xᵢ Xⱼ for a fixed symmetric matrix A. The observations may have different fourth moments.

[ELU.quadraticValue_moments](../../ELU/Probability/QuadraticForm.lean) gives Q in L², E[Q] = v tr(A) and

    Var(Q) = Σᵢ Aᵢᵢ² Var(Xᵢ²) + 2v² Σᵢ≠ⱼ Aᵢⱼ².

The last sum is ordered. Each product is uncorrelated with all but its identical and reversed pairs. In the shared-index case the observation appearing only once has zero mean and is independent of the remaining factors. Diagonal pairs contribute once. The [two-coordinate check](../../examples/QuadraticForm.lean) verifies the factor 4 for one unordered pair.

For B bounding every Var(Xᵢ²) and 2v², `quadraticValue_tail` gives probability at most B Σᵢⱼ Aᵢⱼ² / t² for deviations at least t > 0. `quadraticValue_gram` rewrites a sum of squared linear forms. `independent_event_le` transfers a uniform probability bound on measurable sections to an independent random environment, adding the probability that the environment lies outside the good set. Dependence between observations and environment is excluded in that step.

## Exponential bound for bounded inputs

Suppose |Xᵢ| ≤ K almost surely with K > 0. Keep independence, centering, a common second moment v and symmetry of A. Write F² = Σᵢⱼ Aᵢⱼ² and H = maxᵢ Σⱼ |Aᵢⱼ|. For r > 0 and r K² H ≤ 1/32, [quadraticValue_exp_tail](../../ELU/Probability/QuadraticTail.lean) gives

    P(|Q − v tr(A)| > t) ≤ 2 exp(4 r² K⁴ F² − r t).

For R,T > 0, H ≤ 2 R T and F² ≤ R T², choose δ > 0 with δ K² ≤ 1/64 and 8 δ K⁴ ≤ ε. Then `quadraticValue_exp_scale` bounds the same probability at t = ε T by 2 exp(−δ ε / (2 R)). The exponent is uniform over matrices satisfying these bounds.

The [moment generating function proof](../../ELU/Probability/QuadraticMGF.lean) rescales to unit bounded inputs and eliminates one independent coordinate at a time using Hoeffding’s lemma. The [rank-one update](../../ELU/Probability/QuadraticUpdate.lean) preserves the absolute row bound and supplies the decrease in squared entries needed by the induction. This native proof uses an absolute row bound. The general Hanson–Wright estimate in terms of the operator norm is outside its scope.

Development proof pending independent statement review.
