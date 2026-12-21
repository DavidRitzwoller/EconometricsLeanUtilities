import ELU.Statistics.Decision.LabelTesting

open MeasureTheory ELU

-- Without any information about the draws, the target one plus
-- their average has positive minimax relative error for every s ≥ 128.
example {s : ℕ} (hs : 128 ≤ s) {Y : Type*} [MeasurableSpace Y] (P : Measure Y)
    [IsProbabilityMeasure P] :
    ENNReal.ofReal (1 / 32) ≤ minimaxRMSE
      (fun _ : LabelPoint (Fin s) (Fin (1 + 1)) Unit Unit ↦ P)
      (fun q ↦ 1 + (∑ j, lobatto 1 (q.1.1 j)) / s) := by
  obtain ⟨p₀,p₁,h⟩ := lobatto_pair le_rfl
  have hβ : 16 * ((1 : ℕ) : ℝ) ^ 4 / s ≤ 1 / 8 := by
    have hs' : (128 : ℝ) ≤ s := by exact_mod_cast hs
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < s)]
    norm_num
    linarith
  have h₀ := labelPrior_probability p₀.toMeasure (Measure.dirac ()) (Fin s) Unit
  have h₁ := labelPrior_probability p₁.toMeasure (Measure.dirac ()) (Fin s) Unit
  have ht := h.label_relative (s := s) (E := Unit) (P := fun _ ↦ P) (α := 0)
    (F := fun q ↦ 1 + (∑ j, lobatto 1 (q.1.1 j)) / s) le_rfl (by omega)
    (Measure.dirac ()) (fun _ _ ↦ measurable_const) zero_lt_one zero_lt_one le_rfl
    (fun _ ↦ by simp) (by intros; simp) (by norm_num) hβ
  simpa using ht
