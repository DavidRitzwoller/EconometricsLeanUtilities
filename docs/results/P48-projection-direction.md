# P48 · Directions in a subspace

## Statement and proof

For a centered Gaussian with symmetric idempotent covariance of positive trace, [ProjectionDirection](../../ELU/Probability/ProjectionDirection.lean) gives almost sure unit length, membership in the range, and invariance under each reflection with normal in the range.

1. Expand the rank-one [reflection matrix](../../ELU/Algebra/ReflectionMatrix.lean) and verify length preservation and invariance of the covariance by congruence. A zero normal gives the identity.
2. By [P47](P47-gaussian-vector.md), projection preserves the law. Use idempotence for support and a coordinate of positive variance to rule out an atom at zero.
3. Apply the measurable [unit direction map](../../ELU/Probability/UnitDirection.lean) to the reflected law. Its value at the origin is zero. Unit length also gives all finite coordinate moments.

## Checks

The [example](../../examples/ProjectionDirection.lean) reflects a direction across the diagonal of the plane. Run `python3 scripts/check.py dev examples/ProjectionDirection.lean`. Native proof. Development API. Independent review pending.
