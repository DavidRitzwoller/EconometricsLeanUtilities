import ELU.Probability.Gaussian.Perturbation.Smoothing.NoiseVariation
import Mathlib.Tactic.Linarith

open ELU Real Matrix MeasureTheory

-- A conditional threshold event in two rows with a common perturbation
-- bound b. Taking p = 1 needs no tail assumption on the event.
example {d : ℕ} (w : Fin d → ℝ) (δ : ℝ) {H : Matrix (Fin 2) (Fin 2) ℝ} {b : ℝ}
    (hh : H.IsHermitian) (hb : 0 ≤ b) (hs : b ≤ 3 / 8) (he : ∀ i j, |H i j| ≤ b) :
    let E := weightedGramEvent (I := Fin 2) w δ 0 1
    let μ := centeredArrayLaw (Fin d) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    lpNorm (fun x ↦ smoothedEvent 1 E H x - smoothedEvent 1 E 0 x - smoothScore 1 E H x)
      2 μ ≤ 12 * exp 1 * noiseSize d 2 b 1 ^ 2 := by
  intro E μ
  have hp (A : Matrix (Fin 2) (Fin 2) ℝ) : (centeredArrayLaw (Fin d) A).real E ≤ 1 := by
    have := centeredArrayLaw_probability (Fin d) A
    exact measureReal_le_one
  have ht := noiseVariation (E := E) (A := 1) (measurableSet_weightedGramEvent _ _ _ _)
    .one zero_le_one hh hb he (by simp; linarith) (le_refl 1)
    (exp_le_one_iff.mpr (by norm_num)) (hp _) (hp _)
  simpa using ht.remainder.bound
