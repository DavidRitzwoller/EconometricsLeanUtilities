/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Distributions.Atomless
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Atomlessness of a product of two centered Gaussian coordinates

Regress the second coordinate on the first. Positive residual variance
gives a continuous conditional law away from the origin. Zero residual
variance gives a nonzero multiple of the square of the first coordinate.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

/-- A real Gaussian of positive variance assigns no mass to any point. -/
theorem gaussian_ae_ne (h : HasGaussianLaw X μ) (hv : 0 < Var[X; μ]) (a : ℝ) :
    ∀ᵐ ω ∂μ, X ω ≠ a := by
  have : NullSingletonClass (μ.map X) := by
    rw [h.map_eq_gaussianReal]
    exact nullSingletonClass_gaussianReal (by simpa using hv)
  apply ae_of_ae_map h.aemeasurable (p := fun x ↦ x ≠ a)
  simp [ae_iff]

/-- Scaling a square by a nonzero constant preserves atomlessness. -/
theorem ae_mul_sq_ne (h : ∀ a, ∀ᵐ ω ∂μ, X ω ≠ a) {b : ℝ} (hb : b ≠ 0) (a : ℝ) :
    ∀ᵐ ω ∂μ, b * X ω ^ 2 ≠ a := by
  by_cases he : ∃ r : ℝ, b * r ^ 2 = a
  · obtain ⟨r, rfl⟩ := he
    filter_upwards [h r, h (-r)] with ω hn hp
    intro heq
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hb heq)).elim hn hp
  · exact ae_of_all _ fun ω hω ↦ he ⟨X ω, hω⟩

/-- If the noise is independent and atomless, the conditional product has
no mass at any point provided the conditioning variable is nonzero a.s. -/
theorem ae_mul_add_ne_of_indep [IsFiniteMeasure μ] (hx : AEMeasurable X μ)
    (hy : AEMeasurable Y μ) (hi : IndepFun X Y μ) (hz : ∀ᵐ ω ∂μ, X ω ≠ 0)
    (h : ∀ a, ∀ᵐ ω ∂μ, Y ω ≠ a) (b a : ℝ) :
    ∀ᵐ ω ∂μ, X ω * (b * X ω + Y ω) ≠ a := by
  refine ae_of_indep_sections hx hy hi (fun z ↦ z.1 * (b * z.1 + z.2) ≠ a)
    (measurableSet_eq_fun (by fun_prop) measurable_const).compl ?_
  filter_upwards [(ae_map_iff hx (measurableSet_singleton (0 : ℝ)).compl).mpr hz] with x hx0
  filter_upwards [ae_map_ne_of_ae_ne hy h (a / x - b * x)] with y hyx
  intro heq
  apply hyx
  rw [eq_sub_iff_add_eq, eq_div_iff hx0]
  rw [mul_comm, add_comm]
  exact heq

/-- The product of two centered, jointly Gaussian variables of strictly
positive marginal variances is atomless, including at perfect correlation. -/
theorem gaussian_ae_mul_ne (h : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) μ)
    (hmx : μ[X] = 0) (hmy : μ[Y] = 0)
    (hx : 0 < Var[X; μ]) (hy : 0 < Var[Y; μ]) (a : ℝ) :
    ∀ᵐ ω ∂μ, X ω * Y ω ≠ a := by
  have := h.isProbabilityMeasure
  let b := cov[X, Y; μ] / Var[X; μ]
  let R := fun ω ↦ Y ω - b * X ω
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hg : HasGaussianLaw (fun ω ↦ (X ω, R ω)) μ := h.map (A.prod (B - b • A))
  have hu := h.fst.memLp_two
  have hv := h.snd.memLp_two
  have hi : IndepFun X R μ := by
    apply hg.indepFun_of_covariance_eq_zero
    dsimp only [R]
    rw [covariance_fun_sub_right hu hv (hu.const_mul _), covariance_const_mul_right,
      covariance_self hu.aemeasurable, div_mul_cancel₀ _ hx.ne', sub_self]
  rcases (variance_nonneg R μ).eq_or_lt with hr | hr
  · have hm : μ[R] = 0 := by
      dsimp only [R]
      rw [integral_sub (hv.integrable one_le_two) ((hu.const_mul _).integrable one_le_two),
        integral_const_mul, hmx, hmy, mul_zero, sub_zero]
    have he := ae_eq_integral_of_variance_eq_zero hg.snd.memLp_two hr.symm
    rw [hm] at he
    have hb : b ≠ 0 := by
      intro hb
      obtain ⟨ω, hω, hn⟩ := (he.and (gaussian_ae_ne h.snd hy 0)).exists
      exact hn (by simpa [R, hb] using hω)
    filter_upwards [he, ae_mul_sq_ne (gaussian_ae_ne h.fst hx) hb a] with ω heq hn
    have he' : Y ω = b * X ω := sub_eq_zero.mp heq
    rwa [he', show X ω * (b * X ω) = b * X ω ^ 2 by ring]
  · have ht := ae_mul_add_ne_of_indep h.fst.aemeasurable hg.snd.aemeasurable hi
      (gaussian_ae_ne h.fst hx 0) (gaussian_ae_ne hg.snd hr) b a
    simpa [R] using ht

end ELU
