module

import ELU.Probability.ConditionalExpectation

/-!
# Conditional-expectation API examples

The hypotheses expose integrability and the conditioning sigma-algebra.
These examples check simultaneous finite-sample centering, full and trivial
conditioning, a conditional variance bound, and a concrete probability measure.
-/

open MeasureTheory Filter
open scoped BigOperators
open ELU

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

-- Finite index sets let us choose one exceptional null set for every coordinate.
example {n : ℕ} (Y : Fin n → Ω → ℝ) (hY : ∀ i, Integrable (Y i) μ) :
    ∀ᵐ ω ∂μ, ∀ i, μ[(fun ω ↦ center (fun j ↦ Y j ω) i) | m] ω =
      center (fun j ↦ μ[Y j | m] ω) i :=
  ae_all_iff.mpr fun i ↦ condexp_center Y hY i

-- Conditioning on all information returns the original measurable variable.
example [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : StronglyMeasurable X)
    (hXi : Integrable X μ) : μ[X | mΩ] = X :=
  condExp_of_stronglyMeasurable le_rfl hX hXi

-- Conditioning on no information returns the unconditional expectation.
-- Mathlib's total definitions make this equation valid even outside L1;
-- its usual probabilistic interpretation additionally requires integrability.
example [IsProbabilityMeasure μ] (X : Ω → ℝ) :
    μ[X | ⊥] = fun _ ↦ ∫ ω, X ω ∂μ :=
  condExp_bot X

-- Conditional Cauchy–Schwarz with the constant variable 1 gives the usual
-- conditional second-moment bound on the squared conditional mean.
example [IsProbabilityMeasure μ] (hm : m ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 μ) :
    ∀ᵐ ω ∂μ, (μ[X | m] ω) ^ 2 ≤ μ[(fun ω ↦ (X ω) ^ 2) | m] ω := by
  have hcs := condexp_cauchySchwarz (m := m) X (fun _ ↦ 1) hX (memLp_const 1)
  simpa only [Pi.mul_def, mul_one, one_pow, condExp_const hm] using hcs

-- Constants satisfy the required square-integrability hypotheses on a concrete
-- probability space, so the feasibility assumptions are jointly satisfiable.
example : MemLp (fun _ : Unit ↦ (2 : ℝ)) 2 (Measure.dirac ()) :=
  memLp_const 2

example : ∀ᵐ ω ∂(Measure.dirac ()),
    ((Measure.dirac ())[(fun _ : Unit ↦ (2 : ℝ)) * (fun _ ↦ 3) | ⊥] ω) ^ 2 ≤
      (Measure.dirac ())[(fun _ : Unit ↦ (2 : ℝ) ^ 2) | ⊥] ω *
        (Measure.dirac ())[(fun _ : Unit ↦ (3 : ℝ) ^ 2) | ⊥] ω :=
  condexp_cauchySchwarz _ _ (memLp_const 2) (memLp_const 3)
