/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Centering
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional-expectation feasibility results

These generic results use mathlib's conditional expectation and almost-everywhere
equality. They establish finite-sample mean and centering compatibility, a
tower-property application, and conditional Cauchy–Schwarz.

The linearity and Cauchy–Schwarz statements hold for arbitrary measures and
conditioning objects under mathlib's total definitions. Their intended
probabilistic applications use a probability measure and a sub-sigma-algebra
`m ≤ mΩ`; the tower-property application states these conditions explicitly.
Integrability or square-integrability requirements are explicit in the relevant
statements. No smooth conditional-mean version at individual conditioning values
or paper-specific stochastic model is selected here.
-/

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators

namespace ELU

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Conditional expectation commutes with the sample mean of finitely many
integrable real random variables, as an almost-everywhere identity. -/
theorem condexp_sampleMean {n : ℕ} (Y : Fin n → Ω → ℝ)
    (hY : ∀ i, Integrable (Y i) μ) :
    μ[(fun ω ↦ sampleMean (fun i ↦ Y i ω)) | m] =ᵐ[μ]
      fun ω ↦ sampleMean (fun i ↦ μ[Y i | m] ω) := by
  have hsum := condExp_finsetSum (s := Finset.univ) (fun i _ ↦ hY i) m
  have heq : (fun ω ↦ sampleMean (fun i ↦ Y i ω)) = (n : ℝ)⁻¹ • ∑ i, Y i := by
    funext ω
    simp [sampleMean, Finset.sum_apply, div_eq_mul_inv, mul_comm]
  rw [heq]
  filter_upwards [condExp_smul ((n : ℝ)⁻¹) (∑ i, Y i) m, hsum] with ω hscale hsum
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hscale hsum
  rw [hscale, hsum]
  simp only [sampleMean, div_eq_mul_inv, mul_comm]

/-- Subtracting the random sample mean commutes with conditional expectation.
This is the finite-sum algebra needed before specializing the paper's residuals. -/
theorem condexp_center {n : ℕ} (Y : Fin n → Ω → ℝ)
    (hY : ∀ i, Integrable (Y i) μ) (i : Fin n) :
    μ[(fun ω ↦ center (fun j ↦ Y j ω) i) | m] =ᵐ[μ]
      fun ω ↦ center (fun j ↦ μ[Y j | m] ω) i := by
  have hmean : Integrable (fun ω ↦ sampleMean (fun j ↦ Y j ω)) μ := by
    simpa only [sampleMean, Finset.sum_apply] using
      (integrable_finsetSum' Finset.univ (fun j _ ↦ hY j)).div_const (n : ℝ)
  have hsub := condExp_sub (hY i) hmean m
  filter_upwards [hsub, condexp_sampleMean Y hY (m := m)] with ω hsub hmean
  simpa only [center, Pi.sub_apply, hmean] using! hsub

/-- Subtracting a conditional expectation gives an error with zero conditional
expectation. The conditioning sigma-algebra is explicitly a sub-sigma-algebra. -/
theorem condexp_sub_condexp [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (X : Ω → ℝ) (hX : Integrable X μ) :
    μ[(fun ω ↦ X ω - μ[X | m] ω) | m] =ᵐ[μ] fun _ ↦ 0 := by
  filter_upwards [condExp_sub (g := μ[X | m]) hX integrable_condExp m,
    condExp_condExp_of_le (μ := μ) (m₁ := m) (m₂ := m) (f := X) le_rfl hm]
    with ω hsub htower
  simpa only [Pi.sub_apply, htower, sub_self] using! hsub

/-- Conditional Cauchy–Schwarz for square-integrable real variables. A single
null set is obtained by first taking all rational linear combinations, then
using continuity of the resulting quadratic polynomial. -/
theorem condexp_cauchySchwarz (X Y : Ω → ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∀ᵐ ω ∂μ, (μ[X * Y | m] ω) ^ 2 ≤
      μ[(fun ω ↦ (X ω) ^ 2) | m] ω * μ[(fun ω ↦ (Y ω) ^ 2) | m] ω := by
  have hXX := hX.integrable_sq
  have hYY := hY.integrable_sq
  have hXY : Integrable (X * Y) μ := hX.integrable_mul hY
  have hpoly (t : ℝ) : ∀ᵐ ω ∂μ,
      0 ≤ t ^ 2 * μ[(fun ω ↦ (X ω) ^ 2) | m] ω +
        (2 * t) * μ[X * Y | m] ω + μ[(fun ω ↦ (Y ω) ^ 2) | m] ω := by
    have heq : (fun ω ↦ (t * X ω + Y ω) ^ 2) =
        t ^ 2 • (fun ω ↦ (X ω) ^ 2) + (2 * t) • (X * Y) +
          (fun ω ↦ (Y ω) ^ 2) := by
      funext ω
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
      ring
    have hnonneg := condExp_nonneg (μ := μ) (m := m)
      (f := fun ω ↦ (t * X ω + Y ω) ^ 2)
      (Eventually.of_forall fun ω ↦ sq_nonneg (t * X ω + Y ω))
    rw [heq] at hnonneg
    filter_upwards [hnonneg,
      condExp_add ((hXX.smul (t ^ 2)).add (hXY.smul (2 * t))) hYY m,
      condExp_add (hXX.smul (t ^ 2)) (hXY.smul (2 * t)) m,
      condExp_smul (t ^ 2) (fun ω ↦ (X ω) ^ 2) m,
      condExp_smul (2 * t) (X * Y) m] with ω hn ha hb hc hd
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb hc hd
    simpa only [Pi.zero_apply, ha, hb, hc, hd] using hn
  have hrat : ∀ᵐ ω ∂μ, ∀ q : ℚ,
      0 ≤ (q : ℝ) ^ 2 * μ[(fun ω ↦ (X ω) ^ 2) | m] ω +
        (2 * (q : ℝ)) * μ[X * Y | m] ω + μ[(fun ω ↦ (Y ω) ^ 2) | m] ω :=
    ae_all_iff.mpr fun q ↦ hpoly q
  filter_upwards [hrat] with ω hrat
  have hall (t : ℝ) : 0 ≤ t ^ 2 * μ[(fun ω ↦ (X ω) ^ 2) | m] ω +
      (2 * t) * μ[X * Y | m] ω + μ[(fun ω ↦ (Y ω) ^ 2) | m] ω := by
    refine Rat.denseRange_cast.induction_on t ?_ hrat
    exact isClosed_le continuous_const (by fun_prop)
  have hdisc : discrim (μ[(fun ω ↦ (X ω) ^ 2) | m] ω)
      (2 * μ[X * Y | m] ω) (μ[(fun ω ↦ (Y ω) ^ 2) | m] ω) ≤ 0 := by
    apply discrim_le_zero
    intro t
    nlinarith [hall t]
  dsimp [discrim] at hdisc
  nlinarith

end ELU
