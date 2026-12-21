# L4 · Berry–Esseen for independent summands

[Normal approximation](topics/normal.md) · [`berryEsseen`](../../ELU/Literature/BerryEsseen/Theorem.lean)

## Source and scope

William Feller, [*An Introduction to Probability Theory and Its Applications*, volume II, second edition](https://www.wiley.com/en-ie/an-introduction-to-probability-theory-and-its-applications-volume-2-2nd-edition-p-9780471257097), Wiley, 1971, Chapter XVI, Section 5, Theorem 2, pp. 544–545, equations (5.13)–(5.26). The text credits the unequal-distribution theorem to Esseen. We checked the second edition and follow Feller's characteristic function proof. The target uses a universal constant in place of Feller's numerical value 6.

## Statement correspondence

[Statement](../../ELU/Literature/BerryEsseen/Statement.lean) defines `ELU.BerryEsseen C`. The [endpoint](../../ELU/Literature/BerryEsseen/Theorem.lean) is `ELU.berryEsseen.{u} : ∃ C : ℝ, 0 < C ∧ BerryEsseen.{u} C`. A single constant works for every probability space in the universe, row length, independent centered real summands with finite third absolute moments, and threshold. In (5.14) the sum of second moments is $v=s_n^2$ and the sum of third absolute moments is $r=r_n$. We require $v>0$. Each summand can have zero variance. The CDF uses closed left half-lines. The right side of (5.15) becomes $Cr/(\sqrt v)^3$.

## Proof blueprint

1. Use [P38](P38-characteristic-comparison.md) to bound the third derivative of a characteristic function by its third absolute moment. Expand at frequency zero.
2. Bound each factor and its Gaussian comparison by a common exponential. Telescope the independent product with [P37](P37-product-comparison.md) as in (5.18) and bound the resulting error on the interval of frequencies in use.
3. [P39](P39-fejer-law.md) and [P40](P40-fourier-smoothing.md) establish the smoothing inequality of (5.16) with absolute constants by convolution with a nonnegative kernel whose Fourier representation uses a bounded interval.
4. [UnitVariance](../../ELU/Literature/BerryEsseen/UnitVariance.lean) uses the cutoff $1/(4r)$ after normalization to unit variance. The product error is bounded by $4rt^3\exp(-t^2/4)$ there. Integrate the product error and remove smoothing.
5. [Theorem](../../ELU/Literature/BerryEsseen/Theorem.lean) standardizes by the positive total standard deviation and verifies the normalized third moment by scaling every summand.

## Verification and review

The [direct example](../../examples/BerryEsseen.lean) discharges independence, moments, centering and positive total variance for a product of standard normal laws of arbitrary positive length. It assigns the closed proof to the target type and derives the inequality for every positive row length without an additional premise. The statement, proof and example passed focused compilation. The library build and compiled axiom audit passed. The statement was compared with (5.13)–(5.15) by Codex, including the change to an unspecified constant. Independent human review pending. Development API.

Run `python3 scripts/check.py dev examples/BerryEsseen.lean`.
