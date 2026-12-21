# P152 · Finite changes of even tensor interactions

[Gaussian chaos and covariance contractions](topics/chaos.md) · [`SignedComponents.tensor`](../../ELU/Algebra/TensorProducts/SignedTensorChange.lean)

## Statement

[SignedComponents.tensor](../../ELU/Algebra/TensorProducts/SignedTensorChange.lean) compares sums of tensor transfers under orthogonal sign patterns. The input is supported on positive even degrees. Each signed matrix and component has norm at most r < 1. Suppose component k has bound b(k), its complement has bound c(k), and the total displacement is bounded by e. After subtracting the component changes, the average error is at most 3 (1 − √r)⁻² e times the sum of b(k)c(k), times the input norm.

## Proof blueprint

An [insertion](../../ELU/Algebra/TensorProducts/WordInsertion.lean) of the difference at each position gives the exact finite change of a tensor power. [Changing the other slots](../../ELU/Algebra/TensorProducts/WordInsertionChange.lean) leaves two marked positions. [Remove terms sharing one common label in all unmarked positions](../../ELU/Algebra/TensorProducts/InsertionInteraction.lean). Every remaining term retains two distinct factors. Apply the [geometric estimate](../../ELU/Algebra/TensorProducts/InsertionBound.lean) twice at √r. Orthogonality of the sign columns [retains the matching inserted label](../../ELU/Algebra/TensorProducts/SignedInsertion.lean) in even degree, by [linearity in its scalar](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/Module/BigOperators.lean#L40). Pass from [words](../../ELU/Algebra/TensorProducts/SignedWordChange.lean) to the Hilbert sum using [P89](P89-tensor-difference.md).

Internal derivation. The example proves exact cancellation in degree two without any contraction assumption.

## Checks

See the [example](../../examples/SignedInsertion.lean). Run `python3 scripts/check.py dev examples/SignedInsertion.lean`. Native proof. Development API. Independent review pending.
