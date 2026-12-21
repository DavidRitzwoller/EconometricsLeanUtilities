# L2 · Gaussian regression on a possibly singular vector

[Regression and projections](topics/regression.md) · [`muirhead_coordinateRegression`](../../ELU/Literature/Muirhead/Theorem.lean)

## Source and scope

Robb J. Muirhead (1982), [Aspects of Multivariate Statistical Theory](https://doi.org/10.1002/9780470316559), pp. 12–13, Theorem 1.2.11(a), equations (13)–(15). The checked edition allows a singular second block. We specialize to a projection in which each response coordinate uses one specified regressor coordinate. The theorem takes the identity in (15) directly. It requires neither inversion of the covariance matrix nor uniqueness of the coefficient matrix.

## Statement correspondence

For jointly Gaussian real vectors $X,Y$ indexed by finite sets, fix a map $k$ from the first index set to the second and real coefficients $b_i$. Require $\operatorname{Cov}(X_i,Y_j)=b_i\operatorname{Cov}(Y_{k(i)},Y_j)$ for every $i,j$. Then the vector with entries $X_i-b_iY_{k(i)}$ is Gaussian, independent of the entire second vector, and has covariance entries
$$
\operatorname{Cov}(X_i,X_l)-b_i\operatorname{Cov}(Y_{k(i)},X_l).
$$
Its means are the corresponding differences of means. This is the residual assertion in part (a). The conditional distribution assertion in part (b) is outside this entry. The [statement](../../ELU/Literature/Muirhead/Statement.lean) is `ELU.GaussianCoordinateRegression`.

## Proof blueprint

Apply the block linear transformation in the proof following (15). Compute the zero cross-covariances by subtraction and apply Mathlib's joint Gaussian independence theorem, which uses characteristic functions. Subtract the fitted component from the second argument in the residual covariance and use the zero cross-covariance. Integrate the coordinate differences to obtain their means.

## Verification and review

The exact target is `ELU.muirhead_coordinateRegression` for arbitrary finite coordinate types and an arbitrary measurable sample space. The [proof](../../ELU/Literature/Muirhead/Theorem.lean) has exactly this type. The [example](../../examples/Muirhead.lean) assigns the theorem to its target and uses a singular pair of duplicated regressors with a nondegenerate independent residual.

The focused build and example, registry check, root build and compiled transitive axiom audit passed. Statement reviewed against part (a) by Codex. Proof closed, checks passed, API experimental. Independent human review pending. The application is responsible for the cross-covariance identity and joint Gaussianity.
