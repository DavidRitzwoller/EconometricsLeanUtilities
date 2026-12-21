# P29 · Absolute and conditional logarithmic tail rates

[Large and moderate deviations](topics/deviations.md) · [`logRate_of_indep_sections`](../../ELU/Asymptotics/ModerateDeviations/ConditionalLogRate.lean)

Let $v$ diverge with $v/d$ tending to zero. Suppose that the centered and scaled variable $(X-m)/s$ satisfies the two logarithmic tail estimates of [P25](P25-weighted-moderate.md) at every diverging level of order smaller than $√d$. Given a positive reference scale $σ$, suppose $s/σ$ tends to one, $m/(σ√v)$ tends to zero and $τ/(σ√v)$ tends to $k>0$. Then the probability of $|X|≥τ$ is eventually positive and its logarithm divided by $v$ tends to $-k^2/2$.

The same limit holds unconditionally for an event of two independent inputs when the estimate holds uniformly over good values of the first input. The exceptional probability must eventually be at most both $1/2$ and $exp(-k^2v/2)$.

1. [LogRate](../../ELU/Asymptotics/ModerateDeviations/LogRate.lean) proves the two-sided exponential bounds for any tolerance and their converse with fixed factors one half and two.
2. [ModerateLevel](../../ELU/Asymptotics/ModerateDeviations/ModerateLevel.lean) proves that both adjusted levels are asymptotically $k√v$. [ModerateAbsolute](../../ELU/Asymptotics/ModerateDeviations/ModerateAbsolute.lean) applies the signed limits separately. Bound the absolute tail from below by the upper tail and from above by the sum.
3. [GramCenterBound](../../ELU/Probability/Gaussian/GramMatrices/GramCenterBound.lean) applies Cauchy–Schwarz to the weighted Gram shift in [P27](P27-weighted-gram.md), retaining the ratio of the Euclidean weight length divided by dimension to the reference scale.
4. [SectionBounds](../../ELU/Asymptotics/ModerateDeviations/SectionBounds.lean) uses the product law and [Fubini's theorem](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Prod.lean#L439-L464) to express the probability as an integral of sections. The lower bound includes the probability of the good set. The upper bound adds the exceptional probability.
5. [ConditionalLogRate](../../ELU/Asymptotics/ModerateDeviations/ConditionalLogRate.lean) uses the filter pulled back to the disjoint union of the good sets to express simultaneous bounds in each row. Integration then gives the exponential bounds of step 1.

The [example](../../examples/ConditionalLogRate.lean) takes independent standard Gaussian variables $Z,W$ and obtains the absolute tail rate for $W+sin Z$ by conditioning on $Z$. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/ConditionalLogRate.lean`.
