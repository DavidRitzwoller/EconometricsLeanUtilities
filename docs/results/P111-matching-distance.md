# P111 · Independent random labels and auxiliary observations

[Statistical decision theory](topics/decision.md) · [`labelPrior_compare`](../../ELU/Statistics/Decision/LabelPrior.lean)

## Statement

A parameter consists of independent draws, uniform finite labels and independent auxiliary noise. The draw projection preserves the product law. For measurable tests bounded in magnitude by one, a uniform bound on the discrepancy after averaging over the auxiliary noise also bounds the discrepancy after integrating out draws and labels.

## Proof blueprint

[LabelPrior](../../ELU/Statistics/Decision/LabelPrior.lean) forms the product measure and identifies the marginal of the draws. With the finite support and singleton measurability hypotheses of the comparison lemma, write the integral as an iterated integral and finite average. Apply the triangle inequality and the uniform conditional bound.

## Mathlib inputs

[Fubini](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Prod.lean#L444)

## Example and review

The [example](../../examples/LabelPrior.lean) computes a two-draw event probability in the presence of three possible labels per draw. Run `python3 scripts/check.py dev examples/LabelPrior.lean`.

Native proof. Development API. Independent review pending.
