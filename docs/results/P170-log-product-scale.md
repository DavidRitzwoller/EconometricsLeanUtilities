# P170 · Ratio consistency with a logarithmic factor

## Statement

Suppose a deterministic sequence is asymptotic to `√(a u log(1/v))` with a positive multiplier, positive reference sequences and a diverging logarithm. Replacing `u` by a ratio-consistent estimate and `v` by a statistic between fixed positive multiples with probability tending to one gives a ratio-consistent estimate of the original sequence. The two estimates may depend on the same data. The second can use other information on the same probability space.

## Proof and sources

Pull back convergence of the first statistic with [preservation of event probabilities](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Dynamics/Ergodic/MeasurePreserving.lean#L151). Use [the log ratio](P162-probability-log.md), multiply the limits, take [a square root](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Real/Sqrt.lean#L461) and cancel the eventually nonzero common scale. The theorem uses Lean's real square root on all inputs. The estimates have positive arguments with probability tending to one.

## Declarations

[Product ratio](../../ELU/Analysis/ProductScale.lean), [change of sample space](../../ELU/Probability/ProbabilityPullback.lean) and [probability limit](../../ELU/Probability/LogProductScale.lean).

## Checks

See the [example](../../examples/LogProductScale.lean). Run `python3 scripts/check.py dev examples/LogProductScale.lean`. Native proof. Development API. Independent review pending.
