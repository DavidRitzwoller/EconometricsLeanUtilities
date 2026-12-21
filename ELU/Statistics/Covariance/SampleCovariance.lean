/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Covariance.SampleCorrelation
public import ELU.Probability.Gaussian.Concentration.GaussianInnerProduct
public import ELU.Analysis.Inequalities.ParameterPerturbation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Sample covariance concentration and separation of correlations
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU
variable {n : ℕ} {Ω J : Type*} [MeasurableSpace Ω]

theorem measurable_sampleCov {x y : Ω → Fin n → ℝ} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun ω ↦ sampleCov (x ω) (y ω)) := by
  unfold sampleCov center sampleMean
  fun_prop

theorem measurable_sampleCorrelation {x y : Ω → Fin n → ℝ}
    (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun ω ↦ sampleCorrelation (x ω) (y ω)) :=
  (measurable_sampleCov hx hy).div
    ((measurable_sampleCov hx hx).mul (measurable_sampleCov hy hy)).sqrt

/-- A fixed separation of population correlations from unity persists
when all three entries of the covariance block are sufficiently close. -/
theorem sampleCorrelation_separation (x y : Fin n → ℝ) {c r : ℝ}
    (hc : 0 < c) (hr : |r| ≤ 1 - c)
    (hx : |sampleCov x x - 1| ≤ c / 64) (hy : |sampleCov y y - 1| ≤ c / 64)
    (ht : |sampleCov x y - r| ≤ c / 64) :
    c / 2 ≤ 1 - sampleCorrelation x y ^ 2 ∧ 1 - sampleCorrelation x y ^ 2 ≤ 1 := by
  have he := scale_correlation_change (D := 0) (by norm_num)
    (by linarith [abs_nonneg r] : c / 64 ≤ 1 / 4)
    (by norm_num : |(1 : ℝ) - 1| ≤ 0) (by norm_num) hx hy (r := r)
    (by simpa using (show |r| ≤ 1 by linarith)) ht
  simp only [one_mul, sqrt_one, div_one] at he
  rw [← sampleCorrelation] at he
  have ht' := abs_sub_le (sampleCorrelation x y) r 0
  simp only [sub_zero] at ht'
  have h : |sampleCorrelation x y| ≤ 1 - c / 2 := by
    linarith only [hc, hr, he, ht', abs_nonneg (√(sampleCov x x * sampleCov y y) - 1)]
  refine ⟨?_, sub_le_self _ (sq_nonneg _)⟩
  nlinarith only [hc, h, abs_nonneg (sampleCorrelation x y), sq_abs (sampleCorrelation x y)]

/-- Chebyshev bound for empirical covariances. The trace loss from
centering may consume at most half the requested tolerance. -/
theorem GaussianArray.sampleCov_tail [Finite J] {μ : Measure Ω} {X : Ω → J → Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix J J ℝ}
    (h : GaussianArray μ (fun ω j ↦ center (X ω j)) A B) (j l : J)
    (hn : 0 < (n : ℝ)) (hj : B j j = 1) (hl : B l l = 1)
    (ha : |B j l| ≤ 1) (hb : |B l j| ≤ 1) {t R : ℝ} (ht : 0 < t)
    (htr : |(∑ i, A i i) / n - 1| ≤ t / 2)
    (hf : (∑ i, ∑ k, A i k ^ 2) ≤ (n : ℝ) ^ 2 * R) :
    μ.real {ω | t < |sampleCov (X ω j) (X ω l) - B j l|} ≤ 8 * R / t ^ 2 := by
  let := Fintype.ofFinite J
  have := h.joint.isProbabilityMeasure
  have hp := h.innerProduct_tail j l (u := n * (t / 2)) (by positivity) hj hl ha hb
  have bound := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hp).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  refine le_trans (measureReal_mono ?_) (bound.trans ?_)
  · intro ω hω
    change t < |sampleCov (X ω j) (X ω l) - B j l| at hω
    let z := (∑ i, A i i) / n * B j l
    have hz : |z - B j l| ≤ t / 2 := by
      unfold z
      rw [← sub_one_mul, abs_mul]
      exact (mul_le_mul htr ha (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hh : t / 2 ≤ |sampleCov (X ω j) (X ω l) - z| := by
      linarith only [hz, hω, abs_sub_le (sampleCov (X ω j) (X ω l)) z (B j l)]
    unfold sampleCov sampleMean z at hh
    rw [div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos hn, le_div_iff₀ hn, mul_comm] at hh
    exact hh
  · refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf
      (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg _)).trans_eq ?_
    field_simp
    ring

end ELU
