import ELU.Statistics.Regression.RemovedCovariance
import Mathlib.Tactic.Linarith

open Matrix ELU

-- The fitted variance stays bounded below when a row has low load.
example {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {D : ℝ} (ha : A.PosSemidef)
    (hs : ∀ i, |∑ j, A i j| ≤ D) (hD : 1 ≤ D)
    (hq : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ D * ∑ j, v j ^ 2)
    (x : Fin n → ℝ) (i : Fin n) (hi : A i i = 1) (hr : D * residualLoad A x i ≤ 1 / 12) :
    let P := Matrix.of (residualWeight x)
    1 / 2 ≤ (P * A * Pᵀ) i i := by
  have h := residual_removalBound ha hs hD hq x i i (r := 1 / 6) (by linarith)
  dsimp only
  linarith [(abs_le.mp h.fitted).1]
