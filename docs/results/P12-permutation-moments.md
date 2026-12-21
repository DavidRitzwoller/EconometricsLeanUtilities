# Permutation moments and sampling

[Resampling and finite populations](topics/resampling.md) · [`permLinear_moments`](../../ELU/Probability/PermutationMoments.lean)

Let π have uniform singleton masses on the permutations of n positions. Let a and w be deterministic real vectors, each summing to zero, and let |wᵢ| ≤ K. For n ≥ 2 write X = Σᵢ aᵢ w_{π(i)}. [permLinear_moments](../../ELU/Probability/PermutationMoments.lean) proves

    E X = 0
    E X² = (Σᵢ wᵢ²) (Σᵢ aᵢ²) / (n − 1)
    E X⁴ ≤ 64 K⁴ (Σᵢ aᵢ²)².

The fourth moment constant is uniform in n and the vectors. The proof allows K = 0. It uses the bijection exchanging positions i and j. For any real test function f on permutations, summing aᵢ w_{π(i)} times the change in f over i and j gives n E[X f(π)] after averaging. The choices f = 1, X and X³ give the three assertions. The cubic step factors the difference of cubes and uses the bounded entries of w. This proof does not require a convex concentration theorem.

## Sampling with replacement

[finite_draws_tail](../../ELU/Probability/FiniteSampling.lean) applies to any probability law on a finite discrete space. For r independent draws and t > 0, the probability that the sample mean of f differs from its expectation by more than t is at most E[f²] / (r t²). It requires r > 0. Choosing f = X² uses the preceding fourth moment.

## A lower tail estimate

[half_mean_lower](../../ELU/Probability/HalfMean.lean) works on any probability space. If X is measurable and square integrable, E X ≥ a > 0 and E X² ≤ C a / 2 with C > 0, then P(X > a/2) ≥ a/(2C). The pointwise inequality 2CX − Ca ≤ X² + C² 1{X > a/2} gives the result by integration.

The [examples](../../examples/PermutationMoments.lean) check the two-position permutation law, averaging ten draws, and the lower bound for a constant variable. These are native proofs. Independent review is pending.
