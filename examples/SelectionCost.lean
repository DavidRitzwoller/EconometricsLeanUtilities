import ELU.Statistics.Selection.SelectionVariance
import ELU.Statistics.Selection.SparseExceptions

open MeasureTheory ProbabilityTheory Matrix Finset ELU
open scoped symmDiff

-- Rerunning a selection rule may change every entry on a sparse
-- graph. Elsewhere only an entrywise probability bound is available.
-- No joint independence between the decisions is required.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n s : ℕ} {U V : Fin n → Fin n → Set Ω} {A B : Ω → Matrix (Fin n) (Fin n) ℝ}
    (ha : SelectionMatrix A U) (hb : SelectionMatrix B V)
    (a : Fin n → Fin n → ℝ) (hs : ∀ i, #{j | j ≠ i ∧ a i j ≠ 0} ≤ s)
    {p : ℝ} (hp : 0 ≤ p) (hz : ∀ i j, a i j = 0 → μ.real (U i j ∆ V i j) ≤ p) :
    (∫ ω, quadraticVariance (A ω - B ω) 1 ∂μ) ≤
      2 * ((n : ℝ) ^ 2 * p + n * ((s : ℝ) + 1)) := by
  have hm : EuclideanBound (1 : Matrix (Fin n) (Fin n) ℝ) 1 := by intro x; simp
  have he := sparse_exception_sum a (fun i j ↦ μ.real (U i j ∆ V i j))
    hs hp zero_le_one hz (fun i j ↦ measureReal_le_one)
  simpa only [Fintype.card_fin, one_pow, mul_one] using
    (ha.expected_change (μ := μ) hb hm).trans (mul_le_mul_of_nonneg_left he (by norm_num))
