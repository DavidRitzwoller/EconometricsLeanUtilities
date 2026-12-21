import ELU.Asymptotics.ModerateDeviations.LogTailInversion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open ELU Filter Real
open scoped Topology

-- The survival function of a Rayleigh variable on the nonnegative half-line.
-- The scale may vary arbitrarily and is strictly positive at every step.
example (u : ℕ → ℝ) (hu : ∀ n, 0 < u n) (q : ℕ → ℝ)
    (hq : ∀ n, ∀ x : ℝ, 0 ≤ x → (q n ≤ x ↔ exp (-(x ^ 2)) ≤ exp (-(u n ^ 2)))) :
    Tendsto (fun n ↦ q n / u n) atTop (𝓝 1) := by
  let p := fun (_ : ℕ) (_ : Unit) (x : ℝ) ↦ exp (-(x ^ 2))
  let v := fun n ↦ exp (-(u n ^ 2))
  have ht : UniformLogTail atTop p v u 1 := by
    intro κ _ ε hε
    refine Eventually.of_forall fun n _ ↦ ⟨exp_pos _, ?_⟩
    have hn := hu n
    simp only [p, v, log_exp, log_inv, neg_neg]
    have he : -((κ * u n) ^ 2) / (u n ^ 2) + κ ^ 2 * 1 = 0 := by field_simp; ring
    rwa [he, abs_zero]
  have hv : ∀ n, 0 < v n ∧ v n < 1 := by
    intro n
    exact ⟨exp_pos _, exp_lt_one_iff.mpr (neg_neg_of_pos (sq_pos_of_pos (hu n)))⟩
  apply ht.tendsto_endpoint zero_lt_one (Eventually.of_forall hv) (Eventually.of_forall hu)
    (Eventually.of_forall fun _ ↦ inferInstance)
  exact Eventually.of_forall fun n x hx ↦ by simpa [p, v] using hq n x hx
