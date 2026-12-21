/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.Tails.GaussianGramTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two weighted Gram entries sharing a row
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real Finset
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] [Finite I] {μ : Measure Ω} {d : ℕ}
  {G : Ω → Fin d → I → ℝ} {A : Matrix I I ℝ} {u v : ℝ}

/-- Rotate the two unshared rows before taking their inner product with
the common row. Only three rows of the covariance are involved. -/
theorem GaussianArray.mixed_gram_tail (h : GaussianArray μ G A 1)
    (w : Fin d → ℝ) (i j k : I) (hi : A i i = 1) (hj : A j j = 1) (hk : A k k = 1)
    (hij : A i j = 0) (hik : A i k = 0) (hjk : A j k = 0) (hkj : A k j = 0)
    (huv : u ^ 2 + v ^ 2 = 1) (δ : ℝ) :
    μ.real {ω | δ ≤ |u * ((∑ a, w a * (G ω a i * G ω a j)) / d) +
      v * ((∑ a, w a * (G ω a i * G ω a k)) / d)|} = gaussianGramTail w δ 1 0 := by
  classical
  let := Fintype.ofFinite I
  let L : Matrix Bool I ℝ := Matrix.of fun b x ↦
    if b then (if x = j then u else 0) + (if x = k then v else 0)
    else if x = i then 1 else 0
  have h1 : (L * A * Lᵀ) false false = 1 := by
    rw [congruence_apply]
    simp [L, ite_mul, mul_ite, hi]
  have h2 : (L * A * Lᵀ) true true = 1 := by
    rw [congruence_apply]
    simp [L, add_mul, mul_add, ite_mul, mul_ite,
      sum_add_distrib, hj, hk, hjk, hkj]
    linarith
  have h3 : (L * A * Lᵀ) false true = 0 := by
    rw [congruence_apply]
    simp [L, mul_add, ite_mul, mul_ite, sum_add_distrib, hij, hik]
  have he (ω : Ω) :
      (∑ a, w a * (mixRows L (G ω) a false * mixRows L (G ω) a true)) / d =
        u * ((∑ a, w a * (G ω a i * G ω a j)) / d) +
        v * ((∑ a, w a * (G ω a i * G ω a k)) / d) := by
    have h0 (a : Fin d) : mixRows L (G ω) a false = G ω a i := by
      simp [mixRows, L, ite_mul]
    have h1' (a : Fin d) : mixRows L (G ω) a true = u * G ω a j + v * G ω a k := by
      simp [mixRows, L, add_mul, ite_mul, sum_add_distrib]
    simp only [h0, h1']
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, Finset.mul_sum, Finset.mul_sum,
      ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun a _ ↦ by ring
  have ht := (h.rows L).gram_tail w false true δ
  simpa only [he, h1, h2, h3, one_mul, sqrt_one, zero_div] using ht

theorem abs_sum_or_abs_diff {x y δ : ℝ} (hx : δ ≤ |x|) (hy : δ ≤ |y|) :
    √2 * δ ≤ |√2 / 2 * x + √2 / 2 * y| ∨
    √2 * δ ≤ |√2 / 2 * x + -(√2 / 2) * y| := by
  have he := mul_le_mul_of_nonneg_left (add_le_add hx hy) (sqrt_nonneg 2)
  rcases le_total 0 x with h1 | h1 <;> rcases le_total 0 y with h2 | h2
  · rw [abs_of_nonneg h1, abs_of_nonneg h2] at he
    exact Or.inl (le_trans (by linarith) (le_abs_self _))
  · rw [abs_of_nonneg h1, abs_of_nonpos h2] at he
    exact Or.inr (le_trans (by linarith) (le_abs_self _))
  · rw [abs_of_nonpos h1, abs_of_nonneg h2] at he
    exact Or.inr (le_trans (by linarith) (neg_le_abs _))
  · rw [abs_of_nonpos h1, abs_of_nonpos h2] at he
    exact Or.inl (le_trans (by linarith) (neg_le_abs _))

/-- Two absolute tails account for the four signed one-sided events. -/
theorem GaussianArray.shared_gram_tail (h : GaussianArray μ G A 1)
    (w : Fin d → ℝ) (i j k : I) (hi : A i i = 1) (hj : A j j = 1) (hk : A k k = 1)
    (hij : A i j = 0) (hik : A i k = 0) (hjk : A j k = 0) (hkj : A k j = 0) (δ : ℝ) :
    μ.real ({ω | δ ≤ |(∑ a, w a * (G ω a i * G ω a j)) / d|} ∩
      {ω | δ ≤ |(∑ a, w a * (G ω a i * G ω a k)) / d|}) ≤
      2 * gaussianGramTail w (√2 * δ) 1 0 := by
  have := h.joint.isProbabilityMeasure
  have hs : (√2 / 2) ^ 2 + (√2 / 2) ^ 2 = 1 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h1 := h.mixed_gram_tail w i j k hi hj hk hij hik hjk hkj hs (√2 * δ)
  have h2 := h.mixed_gram_tail w i j k hi hj hk hij hik hjk hkj
    (u := √2 / 2) (v := -(√2 / 2)) (by rwa [neg_sq]) (√2 * δ)
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add h1.le h2.le))
  intro ω hω
  exact abs_sum_or_abs_diff hω.1 hω.2

end ELU
