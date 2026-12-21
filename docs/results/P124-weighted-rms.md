# P124 · Weighted root mean squares

[Estimation and selection](topics/selection.md) · [`weightedRMS_stable`](../../ELU/Statistics/Decision/WeightedRMS.lean)

## Statement and proof blueprint

[WeightedRMS](../../ELU/Statistics/Decision/WeightedRMS.lean) studies the square
root of the sample average of xᵢ²/qᵢ. For nonnegative denominators
this is the Euclidean norm of the vector with coordinates xᵢ/√qᵢ
divided by the square root of the sample size. A common positive
lower bound c on the denominators bounds its change by the root
mean square of the change divided by √c.

For contrasts relative to an anchor and denominators in (0,1],
the squared norm is at least the squared distance from the anchor
to the sample mean plus the average squared deviation from that
mean. Expand the square and use zero sum of centered entries.

## Sources

Native proof using the [Euclidean norm formula](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/InnerProductSpace/PiL2.lean#L163)
and [finite centering](../../ELU/Algebra/Centering.lean#L50).

## Related calculation

For real $x,y,a,b$ with $b\ge0$, `sqrt_sq_add_transfer` also gives $\sqrt{x^2+a}\le\sqrt{y^2+b}+|x-y|+\sqrt{\max(0,a-b)}$. Bound $|x|$ by $|y|+|x-y|$, use $|y|\le\sqrt{y^2+b}$ and square the nonnegative upper bound.

## Checks

See the [example](../../examples/WeightedRMS.lean). Run `python3 scripts/check.py dev examples/WeightedRMS.lean`. Native proof. Development API. Independent review pending.
