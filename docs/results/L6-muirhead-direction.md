# L6 · Projected Gaussian direction moments

[Gaussian moments and quadratic forms](topics/gaussian-moments.md) · [`muirhead_direction_moments`](../../ELU/Literature/MuirheadDirection/Theorem.lean)

## Source and scope

Robb J. Muirhead (1982), [Aspects of Multivariate Statistical Theory](https://doi.org/10.1002/9780470316559), pp. 38–39, Theorems 1.5.6 and 1.5.7(ii). We checked the original statements and proofs. The first gives a uniform direction for a spherical law with no atom at zero. The second identifies a quadratic form in that direction for a symmetric idempotent matrix of rank $k$. We prove the moment consequence for $k=1$ for a standard Gaussian in the range of a finite orthogonal projection. The proof uses the orthogonal invariance in the argument for Theorem 1.5.6.

## Statement correspondence

The [statement](../../ELU/Literature/MuirheadDirection/Statement.lean) is `ELU.GaussianDirectionMoments Ω I`. The [endpoint](../../ELU/Literature/MuirheadDirection/Theorem.lean) is `ELU.muirhead_direction_moments (Ω I : Type*) [MeasurableSpace Ω] [Fintype I] : GaussianDirectionMoments Ω I`. Write $P$ for the projection and $m$ for its trace. A centered Gaussian of covariance $P$ is standard in its range. For every $v$ and nonnegative integer $q$, the even moment of its directional component along $v$ equals
$$
(v^\top P v)^q \prod_{j=0}^{q-1}\frac{2j+1}{m+2j}.
$$
For $m>1$ and $Pv\ne0$ the product is the order-$q$ moment of a beta variable with parameters $1/2$ and $(m-1)/2$. At $m=1$ the formula remains valid by the proof. The zero component and empty product are included. The endpoint covers this moment assertion only. It makes no claim of a beta density at a degenerate parameter.

## Proof blueprint

1. Use equality in law from the covariance matrix to check reflection invariance of the direction in the projected space. Verify support and unit length almost surely.
2. Reflect across the hyperplane with normal $Pv$ to relate the mixed moment with one coordinate factor to the next even moment.
3. Vary $v$ in one coordinate. Use [P41](P41-affine-product-moment.md) for the polynomial moment derivatives. Sum over coordinates and apply the unit length identity.
4. Divide the resulting recursion by the positive dimension plus twice the moment index and iterate.

## Verification and review

Source and target compared by Codex. The [example](../../examples/MuirheadDirection.lean) checks the complete signature and computes a fourth moment in three dimensions. Run `python3 scripts/check.py dev examples/MuirheadDirection.lean`. Independent review pending. Development API.
