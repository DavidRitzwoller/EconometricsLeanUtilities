# P82 · Tensor powers of Euclidean contractions

[Gaussian chaos and covariance contractions](topics/chaos.md) · [`tensorPower_bound`](../../ELU/Algebra/TensorProducts/WordOperator.lean)

## Statement and proof

[**ExponentialTensor**](../../ELU/Algebra/TensorProducts/ExponentialTensor.lean) stores the normalized tensor $t^{\otimes m}/\sqrt{m!}$ in the Euclidean space on words of length $m$. Its pairing with the normalized tensor of $s$ is $(s^\top t)^m/m!$. Summing with [the exponential series](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Normed/Algebra/Exponential.lean) gives the exponential kernel.

[**MatrixContraction**](../../ELU/Algebra/TensorProducts/MatrixContraction.lean) gives bounds in coordinates. For nonnegative $r$, the predicate `EuclideanBound A r` bounds the Euclidean operator norm by $r$. [**WordOperator**](../../ELU/Algebra/TensorProducts/WordOperator.lean) applies one rectangular operator per letter. Splitting off the first letter and summing the remaining squared coordinates proves the product bound, also for zero letters.

[**HilbertBlocks**](../../ELU/Algebra/TensorProducts/HilbertBlocks.lean) applies a uniformly bounded family on a [Hilbert direct sum](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/InnerProductSpace/l2Space.lean). [**TensorTransfer**](../../ELU/Algebra/TensorProducts/TensorTransfer.lean) lifts a contraction to the sum of all degrees. If every degree below $k$ vanishes, the norm is at most $r^k$ times the input norm for $0\le r\le1$. The example treats the arithmetic mean on two coordinates.

## Checks

See the [example](../../examples/TensorTransfer.lean). Run `python3 scripts/check.py dev examples/TensorTransfer.lean`. Native proof. Development API. Independent review pending.
