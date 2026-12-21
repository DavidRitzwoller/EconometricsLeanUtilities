/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Concentration.ConditionalGaussianBand
public import ELU.Statistics.Regression.GaussianRegression
public import ELU.Probability.Gaussian.Concentration.GaussianNormTail
public import ELU.Algebra.Projections.ResidualCovariance

/-!
# Boundary bands for a Gaussian inner product
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real Finset
namespace ELU

variable {Ω I J : Type*} [MeasurableSpace Ω] [Finite I]
  {μ : Measure Ω} {X : Ω → J → I → ℝ} {A : Matrix I I ℝ} {B : Matrix J J ℝ}

/-- Regression of the second row on the first leaves a Gaussian vector
whose covariance is the residual variance factor times the column covariance. -/
theorem GaussianArray.row_regression [Finite J] (h : GaussianArray μ X A B) (i k : I)
    (hi : A i i = 1) (hk : A k k = 1) (hs : A k i = A i k) :
    GaussianVector μ (fun ω j ↦ X ω j k - A i k * X ω j i) ((1 - A i k ^ 2) • B) ∧
    IndepFun (fun ω j ↦ X ω j i) (fun ω j ↦ X ω j k - A i k * X ω j i) μ := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  obtain ⟨hg,hi'⟩ := h.transpose.regress i (fun _ : Unit ↦ k) hi (fun _ ↦ hs)
  refine ⟨⟨hg.joint.eval (), hg.mean (), ?_⟩, hi'.symm.comp measurable_id
    (measurable_pi_apply ())⟩
  intro j l
  have he := hg.cov () () j l
  simp only [regressCols, residualCov, Matrix.of_apply, hk] at he
  rw [Matrix.smul_apply, smul_eq_mul, sq, mul_comm]
  exact he

/-- Uniform and relative bounds for the same unnormalized Gram entry.
The conditional variance is bounded below by c² times the squared length
of the first row. -/
theorem GaussianArray.gram_band [Fintype J] [DecidableEq J] (h : GaussianArray μ X A B) (i k : I)
    (hi : A i i = 1) (hk : A k k = 1) (hs : A k i = A i k)
    (hb : B.IsHermitian) {c C w q α : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hr : c ≤ 1 - A i k ^ 2)
    (hl : ∀ x : J → ℝ, c * (∑ j, x j ^ 2) ≤ ∑ j, ∑ l, x j * B j l * x l)
    (hu : ∀ j, hb.eigenvalues j ≤ C) (ht : 0 < ∑ j, B j j)
    (δ : ℝ) (hw : 0 < w) (ha : 0 < α) (hq : 0 ≤ q)
    (hd : 3 * w ≤ q * √(c ^ 2 * ((∑ j, B j j) / 2))) :
    μ.real {ω | |(|∑ j, X ω j i * X ω j k| - δ)| ≤ w} ≤
      2 * min q (α * μ.real {ω | δ ≤ |∑ j, X ω j i * X ω j k|} +
        (1 + α⁻¹) * q ^ 2) + exp (-((∑ j, B j j) / (16 * C))) := by
  obtain ⟨hg,hi'⟩ := h.row_regression i k hi hk hs
  let S := {x : J → ℝ | (∑ j, x j ^ 2) ≤ (∑ j, B j j) / 2}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  let m (x : J → ℝ) := A i k * ∑ j, x j ^ 2
  have hm : Measurable m := by unfold m; fun_prop
  have he (ω : Ω) :
      m (fun j ↦ X ω j i) +
        (fun j ↦ X ω j i) ⬝ᵥ (fun j ↦ X ω j k - A i k * X ω j i) =
      ∑ j, X ω j i * X ω j k := by
    unfold m dotProduct
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  have hx := (h.transpose.column i hi).joint.aemeasurable
  have hv (x : J → ℝ) (hxs : x ∉ S) :
      c ^ 2 * ((∑ j, B j j) / 2) ≤ x ⬝ᵥ (((1 - A i k ^ 2) • B) *ᵥ x) := by
    have hv' := (mul_le_mul_of_nonneg_left
      (not_le.mp (show ¬(∑ j, x j ^ 2) ≤ (∑ j, B j j) / 2 from hxs)).le hc.le).trans (hl x)
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      show x ⬝ᵥ (B *ᵥ x) = ∑ j, ∑ l, x j * B j l * x l by
        simpa only [star_trivial] using real_quadratic_apply B x, sq, mul_assoc]
    exact mul_le_mul hr hv' (by positivity) (hc.le.trans hr)
  have hp := hg.random_linear_band hx hi' (u := id) measurable_id hm hS δ hw ha hq
    (fun x hxs ↦ ⟨lt_of_lt_of_le (by positivity) (hv x hxs),
      hd.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hv x hxs)) hq)⟩)
  simp only [id_eq, he] at hp
  exact hp.trans (add_le_add le_rfl (h.transpose.norm_lower_tail hb i hi hC hu))

end ELU
