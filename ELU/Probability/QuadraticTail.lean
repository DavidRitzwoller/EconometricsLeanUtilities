/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.QuadraticMGF
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# A row-sum exponential bound for bounded quadratic forms

The free parameter permits direct use with deterministic envelopes for
both the squared Frobenius norm and the maximum absolute row sum.
No division by either matrix norm is required.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal
namespace ELU

variable {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}


variable [Fintype ι]

theorem quadraticValue_exp_one (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X μ)
    {K v : ℝ} (hk : 0 < K) (hb : ∀ j, ∀ᵐ w ∂μ, |X j w| ≤ K)
    (hz : ∀ j, (∫ w, X j w ∂μ) = 0) (hv : ∀ j, (∫ w, X j w ^ 2 ∂μ) = v)
    (A : ι → ι → ℝ) (hs : ∀ j k, A j k = A k j) {r : ℝ}
    (hr : ∀ j, |r| * K ^ 2 * (∑ k, |A j k|) ≤ 1 / 32) (t : ℝ) :
    μ.real {w | t ≤ r * (quadraticValue A (fun j ↦ X j w) - v * ∑ j, A j j)} ≤
      exp (4 * (r * K ^ 2) ^ 2 * (∑ j, ∑ k, A j k ^ 2) - t) := by
  let Y := fun j w ↦ X j w / K
  let B := fun j k ↦ r * K ^ 2 * A j k
  let m := fun _ : ι ↦ v / K ^ 2
  have hy (j) : Measurable (Y j) := (hm j).div_const K
  have hiy : iIndepFun Y μ := hi.comp (fun _ x ↦ x / K) fun _ ↦ measurable_id.div_const _
  have hby (j) : ∀ᵐ w ∂μ, |Y j w| ≤ 1 := by
    filter_upwards [hb j] with w h
    unfold Y
    rwa [abs_div,abs_of_pos hk,div_le_iff₀ hk,one_mul]
  have hzy (j) : (∫ w, Y j w ∂μ) = 0 := by simp [Y,integral_div,hz]
  have hvy (j) : (∫ w, Y j w ^ 2 ∂μ) = m j := by simp [Y,m,div_pow,integral_div,hv]
  have hu (j) : m j ∈ Set.Icc 0 1 := by
    rw [← hvy j]
    refine ⟨integral_nonneg fun _ ↦ sq_nonneg _,?_⟩
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrable_const (1 : ℝ)) ?_).trans_eq (by simp)
    filter_upwards [hby j] with w h
    nlinarith [sq_abs (Y j w),abs_nonneg (Y j w)]
  have hr' (j) (_ : j ∈ univ) : (∑ k, |B j k|) ≤ 1 / 32 := by
    simpa only [B,abs_mul,abs_of_nonneg (sq_nonneg K),← mul_sum] using hr j
  have ht := quadCenter_mgf hy hiy hby hzy m hvy hu univ B
    (fun j k ↦ by unfold B; rw [hs j k]) hr'
  let F := fun w ↦ exp (quadCenter univ B m (fun j ↦ Y j w))
  have hF : Integrable F μ := quadCenter_exp_integrable hy hby univ B m
  have hc (w) : quadCenter univ B m (fun j ↦ Y j w) =
      r * (quadraticValue A (fun j ↦ X j w) - v * ∑ j, A j j) := by
    unfold quadCenter quadraticValue B Y m
    rw [mul_sub,mul_sum,← mul_assoc r v,mul_sum]
    congr 1
    · exact sum_congr rfl fun j _ ↦ by
        rw [mul_sum]
        exact sum_congr rfl fun k _ ↦ by field_simp
    exact sum_congr rfl fun j _ ↦ by field_simp
  have hM : quadMass univ B = (r * K ^ 2) ^ 2 * ∑ j, ∑ k, A j k ^ 2 := by
    unfold quadMass B
    simp only [mul_pow,← mul_sum]
  rw [hM,← mul_assoc] at ht
  rw [exp_sub,le_div_iff₀ (exp_pos _),mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos t).le).trans
    ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ (exp_pos _).le)
      hF (exp t)).trans ht)
  intro w hw
  change exp t ≤ exp (quadCenter univ B m (fun j ↦ Y j w))
  rwa [exp_le_exp,hc]

theorem quadraticValue_exp_tail (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X μ)
    {K v : ℝ} (hk : 0 < K) (hb : ∀ j, ∀ᵐ w ∂μ, |X j w| ≤ K)
    (hz : ∀ j, (∫ w, X j w ∂μ) = 0) (hv : ∀ j, (∫ w, X j w ^ 2 ∂μ) = v)
    (A : ι → ι → ℝ) (hs : ∀ j k, A j k = A k j) {r : ℝ} (hp : 0 < r)
    (hr : ∀ j, r * K ^ 2 * (∑ k, |A j k|) ≤ 1 / 32) (t : ℝ) :
    μ {w | t < |quadraticValue A (fun j ↦ X j w) - v * ∑ j, A j j|} ≤
      ENNReal.ofReal (2 * exp (4 * (r * K ^ 2) ^ 2 * (∑ j, ∑ k, A j k ^ 2) - r * t)) := by
  have h₁ := quadraticValue_exp_one hm hi hk hb hz hv A hs (r := r)
    (by rwa [abs_of_pos hp]) (r * t)
  have h₂ := quadraticValue_exp_one hm hi hk hb hz hv A hs (r := -r)
    (by rwa [abs_neg,abs_of_pos hp]) (r * t)
  rw [neg_mul r (K ^ 2),neg_sq] at h₂
  rw [← ofReal_measureReal (μ := μ),two_mul]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add h₁ h₂)))
  intro w hw
  simp only [Set.mem_ofPred_eq,Set.mem_union] at hw ⊢
  rcases lt_abs.mp hw with h | h
  · exact Or.inl (mul_le_mul_of_nonneg_left h.le hp.le)
  exact Or.inr (by rw [neg_mul,← mul_neg]; exact mul_le_mul_of_nonneg_left h.le hp.le)

/-- Relative tail with deterministic norm bounds. The same positive exponent
works for every matrix satisfying the two bounds at its own scale. -/
theorem quadraticValue_exp_scale (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X μ)
    {K v : ℝ} (hk : 0 < K) (hb : ∀ j, ∀ᵐ w ∂μ, |X j w| ≤ K)
    (hz : ∀ j, (∫ w, X j w ∂μ) = 0) (hv : ∀ j, (∫ w, X j w ^ 2 ∂μ) = v)
    (A : ι → ι → ℝ) (hs : ∀ j k, A j k = A k j) {δ R T ε : ℝ}
    (hd : 0 < δ) (hR : 0 < R) (hT : 0 < T)
    (h₁ : δ * K ^ 2 ≤ 1 / 64) (h₂ : 8 * δ * K ^ 4 ≤ ε)
    (hr : ∀ j, (∑ k, |A j k|) ≤ 2 * R * T)
    (hf : (∑ j, ∑ k, A j k ^ 2) ≤ R * T ^ 2) :
    μ {w | ε * T < |quadraticValue A (fun j ↦ X j w) - v * ∑ j, A j j|} ≤
      ENNReal.ofReal (2 * exp (-(δ * ε / 2) / R)) := by
  let r := δ / (R * T)
  have hp : 0 < r := by unfold r; positivity
  have ht (j) : r * K ^ 2 * (∑ k, |A j k|) ≤ 1 / 32 := by
    refine (mul_le_mul_of_nonneg_left (hr j) (by positivity)).trans ?_
    rw [show r * K ^ 2 * (2 * R * T) = 2 * (δ * K ^ 2) by unfold r; field_simp]
    linarith only [h₁]
  refine (quadraticValue_exp_tail hm hi hk hb hz hv A hs hp ht _).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)))
  refine (sub_le_sub (mul_le_mul_of_nonneg_left hf
    (by positivity : 0 ≤ 4 * (r * K ^ 2) ^ 2)) le_rfl).trans ?_
  unfold r
  field_simp
  linarith only [h₂,mul_le_mul_of_nonneg_left h₂ hd.le]

end ELU
