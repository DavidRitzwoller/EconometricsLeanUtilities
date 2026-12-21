# P74 · Gaussian array comparison

[Gaussian comparison and perturbations](topics/comparison.md) · [`GaussianArray.eventCov_distance`](../../ELU/Probability/Gaussian/Comparison/GaussianArrayComparison.lean)

## Statement

Consider two centered Gaussian arrays with $d$ independent columns of covariance $A$ and $C$, respectively. Both matrices are positive definite and $x^\top A x\ge c\|x\|_2^2$ for $c>0$. For every measurable event the absolute difference of probabilities is at most $3\sqrt d\,\|C-A\|_{\mathrm F}/(2c)$. For the covariance of any two event indicators the constant is $9/(2c)$. The dimension and number of columns are arbitrary finite cardinals.

## Proof blueprint

1. [RelativeCovariance](../../ELU/Probability/Gaussian/Likelihood/RelativeCovariance.lean) constructs a symmetric positive root $R$ of $A$ and uses $S=R^{-1}$ to whiten it. Diagonalize $SCS^\top$ with eigenvalues $u_i>0$. A common matrix $L$ satisfies $LL^\top=A$ and $L\operatorname{diag}(u)L^\top=C$.
2. [FrobeniusCongruence](../../ELU/Algebra/Matrices/FrobeniusCongruence.lean) sums $c\|Sx\|_2^2\le\|x\|_2^2$ over columns and rows. Apply it to $C-A$ and expand the squared deviations using trace and sum of squared eigenvalues. This gives $c^2\sum_i(u_i-1)^2\le\|C-A\|_{\mathrm F}^2$.
3. [GaussianArrayLaw](../../ELU/Probability/Gaussian/Arrays/GaussianArrayLaw.lean) identifies both laws by [P47](P47-gaussian-vector.md). Apply [L8](L8-gaussian-tv.md) to the preimage of the event under the common map. Each variance occurs $d$ times.
4. [GaussianArrayComparison](../../ELU/Probability/Gaussian/Comparison/GaussianArrayComparison.lean) applies [EventCovarianceDistance](../../ELU/Probability/Distributions/EventCovarianceDistance.lean) to the intersection and the two marginal probabilities. The example reduces the bound to $9e$ when $d=4$ and the scalar variance increases from one to $1+e$.

## Checks

See the [example](../../examples/GaussianArrayComparison.lean). Run `python3 scripts/check.py dev examples/GaussianArrayComparison.lean`. Native proof. Development API. Independent review pending.
