import ELU.Asymptotics.ModerateDeviations.GaussianProductModerate
import Mathlib.Tactic.FieldSimp

open ELU MeasureTheory ProbabilityTheory Filter Real
open scoped Topology

-- In row n there are n^4 equally weighted products and the deviation
-- level is n. The first row can be empty. Correlation can change arbitrarily.
example (ρ : ℕ → ℝ) (hr : ∀ n, |ρ n| ≤ 1) :
    ModerateTails atTop (fun n : ℕ ↦ Measure.pi fun _ : Fin (n ^ 4) ↦ standardPair)
      (fun n z ↦ ∑ j : Fin (n ^ 4), (1 / √((n : ℝ) ^ 4)) * standardizedProduct (ρ n) (z j))
      (fun n ↦ (n : ℝ)) := by
  let d := fun n : ℕ ↦ n ^ 4
  let w := fun n (_ : Fin (d n)) ↦ (1 : ℝ)
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd (n : ℕ) : √(d n : ℝ) = (n : ℝ) ^ 2 := by
    rw [show (d n : ℝ) = ((n : ℝ) ^ 2) ^ 2 by simp [d, ← pow_mul]]
    exact Real.sqrt_sq (sq_nonneg _)
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) / √(d n : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hn).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n h
    rw [hd, Function.comp_apply]
    have hp : (0 : ℝ) < n := by exact_mod_cast h
    field_simp
  have he : ∀ᶠ n in atTop, |ρ n| ≤ 1 ∧ 0 < (∑ j, w n j ^ 2) ∧
      ∀ j, |w n j / √(∑ k, w n k ^ 2)| ≤ 1 / √(d n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n h
    refine ⟨hr n, ?_, ?_⟩
    · simp [w, d, h]
    · intro j
      simp [w, abs_of_nonneg (Real.sqrt_nonneg _)]
  simpa [w, d] using moderateTails_standardPair (d := d) (w := w) hn ht he
