import ELU.Probability.Gaussian.GramMatrices.Tails.SharedGram
import ELU.Probability.Gaussian.GramMatrices.Tails.GaussianGramRate
import Mathlib.Tactic.FieldSimp

open ELU MeasureTheory ProbabilityTheory Real Matrix Filter
open scoped Topology

-- The two entries are not independent, even when the row covariance
-- is the identity. The common row is evaluated at index zero.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {G : Ω → Fin n → Fin 3 → ℝ} (h : GaussianArray μ G 1 1) (δ : ℝ) :
    μ.real ({ω | δ ≤ |(∑ a, G ω a 0 * G ω a 1) / n|} ∩
      {ω | δ ≤ |(∑ a, G ω a 0 * G ω a 2) / n|}) ≤
      2 * gaussianGramTail (fun _ : Fin n ↦ 1) (√2 * δ) 1 0 := by
  simpa only [one_mul] using h.shared_gram_tail (fun _ ↦ 1) 0 1 2
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) δ

-- For equal weights, raising the threshold by √2 doubles the rate.
example (v : ℕ → ℝ) (hv : Tendsto v atTop atTop)
    (hd : Tendsto (fun n ↦ v n / (n : ℝ)) atTop (𝓝 0)) :
    LogRate atTop (fun n ↦ gaussianGramTail (fun _ : Fin n ↦ 1)
      (√2 * (√(n : ℝ) / n * √(v n))) 1 0) v 1 := by
  have he : (√2 : ℝ) ^ 2 / 2 = 1 := by rw [sq_sqrt (by norm_num)]; norm_num
  refine he ▸ gaussianGramTail_rate (d := id) (w := fun n _ ↦ 1)
    (τ := fun n ↦ √2 * (√(n : ℝ) / n * √(v n))) (K := 1) hv hd
    (by positivity : 0 < √2) ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hv.eventually (eventually_gt_atTop 0)] with n hn h
    simp [gramScale]
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp [hn, abs_of_nonneg (Real.sqrt_nonneg _)]
