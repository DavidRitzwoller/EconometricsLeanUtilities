import ELU.Statistics.Selection.CalibratedRegret
import Mathlib.Tactic.Linarith

open ELU

-- Scores equal their population values less a unit scale penalty.
-- If all biases are nonpositive, both regrets are bounded by a
-- multiple of the scale at the bias optimizer.
example {J : Type*} [Fintype J] [Nonempty J] [LinearOrder J]
    (b σ L : J → ℝ) (hb : ∀ j, b j ≤ 0) (hσ : ∀ j, 0 ≤ σ j)
    (hl : ∀ j, |b j| ≤ L j) (hu : ∀ j, L j ≤ |b j| + σ j) :
    let k := lastMax fun i ↦ 1 + b i - σ i
    let j := lastMin fun i ↦ |b i|
    abs (|b k| - |b j|) ≤ σ j ∧ |L k - L (lastMin L)| ≤ 2 * σ j := by
  intro k j
  have h := calibrated_regret (score := fun i ↦ 1 + b i - σ i) (a := σ j)
    (u := 1) hb le_rfl zero_lt_one hσ zero_le_one
    (fun i ↦ by linarith) (by unfold j; linarith) hl
    (fun i ↦ by simpa using hu i)
  simpa only [mul_zero, zero_add, div_one, add_zero, one_mul, two_mul] using h
