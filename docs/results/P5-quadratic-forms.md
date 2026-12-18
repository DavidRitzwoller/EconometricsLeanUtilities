# Quadratic forms

For a finite family of independent measurable centered real observations with common second moment v and square-integrable squares, let Q = Σᵢⱼ Aᵢⱼ Xᵢ Xⱼ for a fixed symmetric matrix A. The observations may have different fourth moments.

[ELU.quadraticValue_moments](../../ELU/Probability/QuadraticForm.lean) gives Q in L², E[Q] = v tr(A) and

    Var(Q) = Σᵢ Aᵢᵢ² Var(Xᵢ²) + 2v² Σᵢ≠ⱼ Aᵢⱼ².

The last sum is ordered. Each product is uncorrelated with all but its identical and reversed pairs. In the shared-index case the observation appearing only once has zero mean and is independent of the remaining factors. Diagonal pairs contribute once. The [two-coordinate check](../../examples/QuadraticForm.lean) verifies the factor 4 for one unordered pair.

For B bounding every Var(Xᵢ²) and 2v², `quadraticValue_tail` gives probability at most B Σᵢⱼ Aᵢⱼ² / t² for deviations at least t > 0. `quadraticValue_gram` rewrites a sum of squared linear forms. `independent_event_le` transfers a uniform probability bound on measurable sections to an independent random environment, adding the probability that the environment lies outside the good set. Dependence between observations and environment is excluded in that step.

Development proof pending independent statement review.
