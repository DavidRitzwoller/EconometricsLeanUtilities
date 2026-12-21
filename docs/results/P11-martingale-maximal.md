# P11 · Finite martingale isometry and maximal inequalities

[Martingales and dependent sums](topics/dependent-sums.md) · [`doob_maximal_second`](../../ELU/Probability/MartingaleMaximal.lean)

**Proved in Lean.** Import [MartingaleMaximal](../../ELU/Probability/MartingaleMaximal.lean) for the conditional or unconditional second-moment inequality. The [examples](../../examples/GaussianBounds.lean) use a standard Gaussian increment. A [completed sign row](../../examples/Haeusler.lean) exercises the unconditional result.

## Contract

On a probability space let $X_i$ be a finite row of measurable square-integrable real random variables. The increasing histories $F_i$ observe all earlier increments. Assume $E[X_i\mid F_i]=0$ almost surely. Write $S_i$ for the partial sum through $i$, $S$ for the terminal sum and $M$ for the maximum of zero and all $|S_i|$. For every sigma field $G$ contained in every $F_i$, `doob_maximal_second_cond` proves

$$
E[M^2\mid G]\le 4E[S^2\mid G]\quad\text{almost surely}.
$$

The unconditional theorem is `doob_maximal_second`. An empty row has zero maximum. The history need not be natural. Conditioning at a random block entrance requires a further application argument that checks which increments are retained and what is known at entry.

## Weighted isometry

[MartingaleIsometry](../../ELU/Probability/MartingaleIsometry.lean) treats any fixed subset of a finite row. For a bounded real weight measurable before each selected jump, the expected weighted square of the selected sum equals the expected weighted sum of the selected conditional variances. The signed weight need not be nonnegative. The empty subset gives zero. The centered form `martingale_weighted_innovation` includes integrability and is applied to both single jumps and tails in [L1](L1-haeusler.md).

## Proof and reuse

[FiniteSums](../../ELU/Algebra/FiniteSums.lean) telescopes a function of initial segments into a difference of endpoints in any additive commutative group. Apply it to $2m^2-4m|s|$ at running maximum $m$ and partial sum $s$. The resulting pathwise inequality controls $M^2$ by $4S^2$ plus a sum with predictable multipliers. The separate result `condExp_predictable_sum` centers such sums given $G$ for arbitrary square-integrable predictable multipliers.

For a threshold crossing bound for a nonnegative submartingale, Mathlib already provides `MeasureTheory.maximal_ineq` in `Mathlib.Probability.Martingale.OptionalStopping`. The ELU result covers the conditional $L^2$ inequality used between (2.24) and (2.25) of Haeusler (1988), p. 285. Its direct finite-row proof uses the same prior-history convention as [P9](P9-martingale-approximation.md).

Native implementation and source comparison by Codex. Independent review, human review and release verification are pending.
