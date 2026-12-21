# P99 · Positive laws with matched higher moments

[Statistical decision theory](topics/decision.md) · [`positive_moment_pair`](../../ELU/Analysis/Interpolation/MatchedMoments.lean)

## Statement

For each positive integer $L$, [positive_moment_pair](../../ELU/Analysis/Interpolation/MatchedMoments.lean) constructs probabilities on $[0,1]$. Their means differ by exactly $1/L^2$ and their moments of orders $2,\dots,L$ are equal. The larger mean is assigned to the second measure. The finite form `lobatto_pair` gives two mass functions on the same $L+1$ nodes, including zero and one.

## Proof blueprint

1. [Lobatto](../../ELU/Analysis/Interpolation/Lobatto.lean) uses [Lagrange interpolation for a derivative](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/LinearAlgebra/Lagrange.lean#L484) on the nodes $\cos(i\pi/L)$. The denominator has the [alternating sign](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/Extremal.lean#L88) and the derivative numerator at one is nonnegative. Evaluate the identity at the Chebyshev polynomial $T_L$, which takes the alternating signs. The [endpoint recurrence](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/RingTheory/Polynomial/Chebyshev.lean#L984) gives $T_L'(1)=L^2$, the absolute sum of the derivative weights.
2. [LobattoMoments](../../ELU/Analysis/Interpolation/LobattoMoments.lean) applies the affine change $x=(1-t)/2$. These are the nodes $\sin^2(i\pi/(2L))$. The transformed derivative weights have absolute sum $2L^2$. Testing against $x^k$ gives one at $k=1$ and zero at every other $0\le k\le L$.
3. [SignedWeights](../../ELU/Analysis/Interpolation/SignedWeights.lean) splits any finite signed vector of total mass zero and positive absolute sum into its normalized positive and negative parts. [MatchedMoments](../../ELU/Analysis/Interpolation/MatchedMoments.lean) pushes these laws forward and checks the support and integrals.
4. [MatchedSeparation](../../ELU/Analysis/Interpolation/MatchedSeparation.lean) applies [P12](P12-permutation-moments.md) to independent samples of size $r>0$. Each sample mean lies on its assigned side of the midpoint at distance at least $1/(4L^2)$ with probability at least $1-16L^4/r$.

The example checks moment orders two and three and specializes the sample bound to 512 draws at order two.

## Checks

See the [example](../../examples/MatchedMoments.lean). Run `python3 scripts/check.py dev examples/MatchedMoments.lean`. Native proof. Development API. Independent review pending.
