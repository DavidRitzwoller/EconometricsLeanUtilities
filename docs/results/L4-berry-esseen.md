# L4 · Berry–Esseen for independent summands

## Source and scope

William Feller, [*An Introduction to Probability Theory and Its Applications*, volume II, second edition](https://www.wiley.com/en-ie/an-introduction-to-probability-theory-and-its-applications-volume-2-2nd-edition-p-9780471257097), Wiley, 1971, Chapter XVI, Section 5, Theorem 2, pp. 544–545, equations (5.13)–(5.26). The text credits the unequal-distribution theorem to Esseen. We checked the second edition and follow Feller's characteristic function proof. The target uses a universal constant in place of Feller's numerical value 6.

## Statement correspondence

[Statement](../../ELU/Literature/BerryEsseen/Statement.lean) defines `ELU.BerryEsseen C`. The intended endpoint is `ELU.berryEsseen.{u} : ∃ C : ℝ, 0 < C ∧ BerryEsseen.{u} C`. A single constant works for every probability space in the universe, row length, independent centered real summands with finite third absolute moments, and threshold. In (5.14) the sum of second moments is $v=s_n^2$ and the sum of third absolute moments is $r=r_n$. We require $v>0$. Each summand can have zero variance. The CDF uses closed left half-lines. The right side of (5.15) becomes $Cr/(\sqrt v)^3$.

## Proof blueprint

1. Use [P38](P38-characteristic-comparison.md) to bound the third derivative of a characteristic function by its third absolute moment. Expand at frequency zero.
2. Bound each factor and its Gaussian comparison by a common exponential. Telescope the independent product with [P37](P37-product-comparison.md) as in (5.18) and bound the resulting error on the interval of frequencies in use.
3. Establish the smoothing inequality of (5.16) with absolute constants by convolution with a nonnegative kernel whose Fourier representation uses a bounded interval.
4. Use a cutoff proportional to the reciprocal of the normalized third moment. Integrate the product error and remove smoothing.
5. Standardize by the positive total standard deviation and check the normalized third moment. The smoothing and standardization steps remain open.

## Verification and review

The [direct example](../../examples/BerryEsseen.lean) discharges independence, moments, centering and positive total variance for a product of standard normal laws of arbitrary positive length. It currently takes the named proposition as a premise. The statement and this conditional example passed focused compilation. Proof in progress. Independent human review pending. Development API.

Run `python3 scripts/check.py dev examples/BerryEsseen.lean`.
