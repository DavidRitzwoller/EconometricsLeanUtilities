import ELU.Statistics.Selection.SelectionTails
import Mathlib.Tactic.Linarith

open ELU MeasureTheory Matrix Finset

-- Uncorrelated selections on disjoint pairs suffice. No constraint on
-- a diagonal selection probability enters the application.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {U : Fin n → Fin n → Set Ω} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (ha : SelectionMatrix A U) (hn : 0 < n) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (hlarge : 2560 ≤ n * p) (hz : ∀ i j, i ≠ j → μ.real (U i j) = p)
    (hd : ∀ i j k l, i ≠ k → i ≠ l → j ≠ k → j ≠ l → eventCov μ (U i j) (U k l) = 0) :
    μ.real {ω | selectionCount (A ω) < (n : ℝ) ^ 2 * p / 2} ≤ 1 / 20 := by
  let a : Matrix (Fin n) (Fin n) ℝ := 1
  have hf (i j) (h : a i j = 0) : i ≠ j := fun he ↦ by subst j; simp [a] at h
  have hs : ∀ i, #{k | k ≠ i ∧ a i k ≠ 0} ≤ 0 := by
    intro i
    simp [a, Matrix.one_apply, eq_comm]
  have ht := ha.count_tail a hs hp (fun i j h ↦ hz i j (hf i j h))
    (fun i j k l u v w z ↦ hd i j k l (hf i k u) (hf i l v) (hf j k w) (hf j l z))
    hn (ε := 1 / 10) (by constructor <;> norm_num) (by push_cast; linarith)
  linarith
