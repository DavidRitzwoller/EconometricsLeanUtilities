# P65 · Two Gram tails and a random reference comparison

## Statement and proof

Write $H(a,c/a)$ for the tail in [P61](P61-gaussian-gram-perturbation.md). Assume that the mean tail with random scale and covariance is at most $P\ge e^{-L}$, $L\ge1$. Suppose $ER^2\le r^2$ for $r>0$. On $R\le 2r$ require $|a-1|+|c|\le D\le1/2$, where $16D(\sqrt{dL}+L)\le1$. Then $H(1,0)+e^{-L}\le3eP$.

1. [GoodEventComparison](../../ELU/Probability/GoodEventComparison.lean) integrates a pointwise comparison, adding the constant times $R^2/(4r^2)$ to cover the exceptional event.
2. [GaussianGramReference](../../ELU/Probability/GaussianGramReference.lean) applies the probability transport bound from P61 on the good event.
3. [GaussianGramDifference](../../ELU/Probability/GaussianGramDifference.lean) subtracts the Taylor expansions at a common independent reference. For radii $2D$ and $2(D+s)$, the deterministic part of the exponential contributes at most $e$ if $32D(\sqrt{dL}+L)\le1$. Only the exponential in $s$ then remains inside a weighted expectation.

The examples give a probability lower bound from a second moment and apply the comparison to a random correlation.

## Checks

See the [example](../../examples/GoodEventComparison.lean). Run `python3 scripts/check.py dev examples/GoodEventComparison.lean`. Native proof. Development API. Independent review pending.
