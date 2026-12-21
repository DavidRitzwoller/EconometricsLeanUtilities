# L8 · Gaussian total variation in relative coordinates

[Gaussian comparison and perturbations](topics/comparison.md) · [`gaussian_tv_upper`](../../ELU/Literature/GaussianTV/Theorem.lean)

## Source and scope

Luc Devroye, Abbas Mehrabian and Tommy Reddad (2023), [The total variation distance between high-dimensional Gaussians with the same mean](https://arxiv.org/pdf/1810.08693v7), Theorem 1.1, p. 2, and Proposition 2.1, p. 5. The proof of the upper bound is on pp. 7–8. We use only the upper bound for positive definite covariances after whitening and rotation.

## Statement correspondence

The [statement](../../ELU/Literature/GaussianTV/Statement.lean) is `ELU.GaussianTVUpper I`. The [endpoint](../../ELU/Literature/GaussianTV/Theorem.lean) is `ELU.gaussian_tv_upper (I : Type*) [Fintype I] : GaussianTVUpper I`. For a finite index set, compare the product of centered normals of positive variances $u_i$ to the standard normal product. For every measurable set the absolute probability difference is at most
$$
\frac32\min\left\{1,\sqrt{\sum_i(u_i-1)^2}\right\}.
$$
The source's eigenvalues $\lambda_i$ are $u_i-1$. [P74](P74-gaussian-array-comparison.md) proves the simultaneous coordinate representation and applies this result to preimages under a common linear map. The lower bound and singular extensions lie outside this entry.

## Proof blueprint

1. Use the unit bound on probability differences. If some $u_i<1/3$, the corresponding absolute deviation exceeds $2/3$, so the unit bound suffices.
2. Otherwise use [L7](L7-pinsker.md) with [P73](P73-diagonal-gaussian.md) to get the specialized entropy comparison in Proposition 2.1. Bound $u_i-1-\log u_i$ by $(u_i-1)^2$ in every coordinate, including the endpoint $1/3$.
3. Take the minimum with the unit bound and retain the stated constant.

## Verification and review

Source and specialization compared by Codex. The [example](../../examples/GaussianTV.lean) checks the advertised signature and a two-dimensional perturbation giving the upper bound $3/8$. Run `python3 scripts/check.py dev examples/GaussianTV.lean`. Independent review pending. Development API.
