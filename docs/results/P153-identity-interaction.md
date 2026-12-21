# P153 · Change of a Gaussian cross interaction at identity margins

## Statement

[identityInteraction_change](../../ELU/Probability/IdentityInteraction.lean) treats two pairs of Gaussian rows with identity marginal covariances and independent columns. The events are invariant under simultaneous changes of signs within rows. Assume the two cross blocks remain admissible when multiplied by t > 1. Let e bound their entry displacement and let |W| dominate their absolute entries. Subtracting the four single-entry covariance changes leaves an error bounded by 4 e times the sum of ordered products |Wᵢ||Wⱼ| for distinct positions, times the common probability bound and the [P152](P152-signed-insertion.md) constant at 1/t.

## Proof blueprint

Use [finite Gaussian chaos transfer](L9-janson.md) and apply the [signed tensor estimate to centered indicators](../../ELU/Probability/SignedEventChange.lean). Standardize all [signed blocks](../../ELU/Probability/SignedBlocks.lean) using a single whitening for each margin. [Transfer back to the events](../../ELU/Probability/SignedBlockEvents.lean). [Sign conjugation](../../ELU/Probability/CrossSigns.lean) preserves the identity margins and the events. Single entries are admissible by the two-coordinate covariance inequality. The [four sign vectors](../../ELU/Probability/EntrySigns.lean) factor into row and column signs. Sum on the product type and use column orthogonality. This extends [P90](P90-cross-estimates.md), using [finite sums of scalar multiples](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/Module/BigOperators.lean#L40) in P152. Internal derivation.

The example specializes the comparison to weighted Gram entries with possibly different weights and thresholds.

## Checks

See the [example](../../examples/IdentityInteraction.lean). Run `python3 scripts/check.py dev examples/IdentityInteraction.lean`. Native proof. Development API. Independent review pending.
