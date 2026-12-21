# L9 · Finite Gaussian chaos transfer

[Gaussian chaos and covariance contractions](topics/chaos.md) · [`gaussian_chaos_transfer`](../../ELU/Literature/Janson/Theorem.lean)

## Source and scope

Svante Janson (1997), *Gaussian Hilbert Spaces*, Cambridge Tracts in Mathematics 129. Chapters [2](https://doi.org/10.1017/CBO9780511526169.003) and [4](https://doi.org/10.1017/CBO9780511526169.005), Theorems 2.6 (p. 18), 4.5 (p. 45) and 4.9 (p. 46), in particular the pairing (4.5). This entry gives the scalar real pairing in finite dimensions. It does not assert a representation theorem for arbitrary Gaussian Hilbert spaces.

## Statement correspondence

The [target](../../ELU/Literature/Janson/Statement.lean) is `GaussianChaosTransfer Ω I J`. The [endpoint](../../ELU/Literature/Janson/Theorem.lean) is

```lean
theorem gaussian_chaos_transfer (Ω I J : Type*) [MeasurableSpace Ω]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] : GaussianChaosTransfer Ω I J
```

The two standard vectors have cross-covariance $S$ and may have singular joint law. With the real Gaussian product measures as marginals, every pair of square-integrable functions has squared coefficient energies summing to their squared norms and cross moment
$$
\sum_{m\ge0}\langle f_m,S^{\otimes m}g_m\rangle .
$$
For every $r\ge0$ bounding the Euclidean norm of $S$, the order-$m$ operator has norm at most $r^m$. Degree zero is included. The conclusion uses a convergent series and an isometric embedding. The norm upper bound suffices, and surjectivity onto a separately defined symmetric subspace is outside this statement.

## Proof blueprint

1. [P81](P81-wick-exponential.md) uses uniqueness of exponential transforms on the orthogonal complement, the density argument behind Theorem 2.6.
2. [P82](P82-tensor-transfer.md) uses ordered tensor coordinates. Every normalized pure power has weight $1/\sqrt{m!}$. There are $m!/\alpha!$ words of multiplicities $\alpha$, so the normalized symmetric coordinate agrees with the generating coefficient $t^\alpha/\sqrt{\alpha!}$. The proof works on the full tensor space and restricts the pairing to the image of the isometry.
3. [P83](P83-gaussian-coefficients.md) identifies exponential vectors by equality of Gram matrices. The mixed generating function is exactly $\exp(s^\top St)$.
4. `StandardCoupling.pairing` proves (4.5) first on the generating family, then by continuity on both spaces. Summing the inner products by degree and applying the tensor operator bound gives the endpoint.

## Verification and review

The [example](../../examples/Janson.lean) assigns the full type and checks coincident standard vectors, including degree zero. Run `python3 scripts/check.py dev examples/Janson.lean`. Native proof. Source and specialization compared by Codex. Independent review pending. Development API.
