# Order-two U-statistics

[Martingales and dependent sums](topics/dependent-sums.md) · [`hoeffding_order_two`](../../ELU/Probability/Hoeffding.lean)

For n ≥ 2, average f(Xᵢ, Xⱼ) over the n(n−1) ordered distinct pairs. If f is symmetric this is the usual unordered average. For directed f, symmetrizing by addition doubles the average. The totalized definition at smaller sample sizes carries no statistical claim.

## Projections

With common probability law ν and mean θ under ν ⊗ ν, the first projection is g(x) = ∫ f(x,y) dν(y) − θ. The second is h(x,y) = f(x,y) − θ − g(x) − g(y). The [decomposition](../../ELU/Probability/Hoeffding.lean) gives U − θ = (2/n) Σᵢ g(Xᵢ) + U(h). The algebra is pointwise. For integrable f, the second-coordinate integral of h vanishes for ν-almost every first argument. Symmetry supplies the same interpretation in the other coordinate.

## Exact variance

[ELU.uStatisticTwo_moments](../../ELU/Probability/UStatistic.lean) assumes measurable independent observations with common law ν, a measurable pointwise symmetric real kernel and finite second moment under ν ⊗ ν. It proves square integrability, unbiasedness and

    Var(U) = 2 [Var(f) + 2(n−2) Var(g)] / [n(n−1)].

The Lean statement uses the marginal integral before subtracting θ, which has the same variance. The proof derives the overlap covariance from the triple product law by Fubini. It counts both orientations of each pair and uses independence for disjoint pairs. Centering the kernel in advance is unnecessary.

This covers order two in Serfling, Approximation Theorems of Mathematical Statistics (1980), §§5.1–5.2. Higher orders remain outside this result. [Examples](../../examples/UStatistic.lean) check a directed kernel on three observations and the n = 2 variance boundary. Development proofs only, pending independent statement review.
