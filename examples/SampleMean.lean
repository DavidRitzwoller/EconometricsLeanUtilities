import ELU.Statistics.Regression.SampleMean
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open ELU MeasureTheory ProbabilityTheory

-- Perfectly dependent observations. The sample average keeps the full variance.
example {n : ℕ} (hn : 0 < n) (m : ℝ) (v : NNReal) :
    (∑ _i : Fin n, ∑ _j : Fin n, cov[id, id; gaussianReal m v]) / (n : ℝ) ^ 2 = v := by
  have h : ∀ _ : Fin n, MemLp (id : ℝ → ℝ) 2 (gaussianReal m v) :=
    fun _ ↦ memLp_id_gaussianReal' 2 (by simp)
  rw [← variance_sampleMean (X := fun _ : Fin n ↦ id) h]
  simp only [sampleMean_const hn, variance_id_gaussianReal]

-- Empirical centering removes this common component exactly.
example (n : ℕ) (i j : Fin n) (m : ℝ) (v : NNReal) :
    cov[fun x ↦ center (fun _ : Fin n ↦ id x) i, fun x ↦ center (fun _ : Fin n ↦ id x) j;
        gaussianReal m v] = 0 := by
  have h : ∀ _ : Fin n, MemLp (id : ℝ → ℝ) 2 (gaussianReal m v) :=
    fun _ ↦ memLp_id_gaussianReal' 2 (by simp)
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  rw [covariance_center (X := fun _ : Fin n ↦ id) (Y := fun _ : Fin n ↦ id) h h i j]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring
