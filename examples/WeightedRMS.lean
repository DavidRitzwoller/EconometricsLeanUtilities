import ELU.Statistics.Decision.WeightedRMS

open ELU Real

-- Perturbing both the individual measurements and the anchor
-- costs at most the root mean square contrast error times two.
example {m : ℕ} (q x y : Fin m → ℝ) (a b : ℝ) (hq : ∀ i, 1 / 4 ≤ q i) :
    |weightedRMS q (fun i ↦ x i - a) - weightedRMS q (fun i ↦ y i - b)| ≤
      2 * √(sampleMean fun i ↦ ((x i - y i) - (a - b)) ^ 2) := by
  have h := weightedRMS_stable (by norm_num : (0 : ℝ) < 1 / 4) hq
    (fun i ↦ x i - a) (fun i ↦ y i - b)
  have e (i) : x i - a - (y i - b) = x i - y i - (a - b) := by ring
  simp only [e] at h
  refine h.trans_eq ?_
  rw [one_div, div_inv_eq_mul, Real.sqrt_mul' _ (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show √(4 : ℝ) = 2 from by norm_num [sqrt_eq_iff_mul_self_eq_of_pos], mul_comm]
