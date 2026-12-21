import ELU.Probability.Gaussian.Perturbation.PairedArrays.MarginalScore
import ELU.Probability.Gaussian.Comparison.GramCovarianceContraction
import Mathlib.Tactic.Linarith

open ELU Real Matrix MeasureTheory

-- When only the first margin changes, the smallness of a single
-- cross correlation enters quadratically, even for a rare selection.
example {d : ℕ} (w : Fin d → ℝ) (δ : ℝ) (i j : Fin 2) {x p b L : ℝ}
    {H : Matrix (Fin 2) (Fin 2) ℝ} (hh : H.IsHermitian)
    (hx : |x| ≤ 1 / 2) (hb : 0 ≤ b) (he : ∀ k l, |H k l| ≤ b)
    (hs : b ≤ 3 / 8) (hl : 1 ≤ L) (hp : exp (-L) ≤ p)
    (h0 : (centeredArrayLaw (Fin d) (1 + 1 : Matrix (Fin 2) (Fin 2) ℝ)).real
      (weightedGramEvent w δ 0 1) ≤ p)
    (h1 : (centeredArrayLaw (Fin d) (1 + (1 + H))).real
      (weightedGramEvent w δ 0 1) ≤ p) :
    let E := weightedGramEvent (I := Fin 2) w δ 0 1
    let R := Matrix.single i j x
    |pairedEventCov (1 + (1 + H)) (1 + 1) R E E - pairedEventCov (1 + 1) (1 + 1) R E E| ≤
      marginalChangeConstant (1 / 2) * x ^ 2 * noiseSize d 2 b L * p := by
  intro E R
  have hm : MeasurableSet E := measurableSet_weightedGramEvent _ _ _ _
  have hf : ∀ y, -y ∈ E ↔ y ∈ E := weightedGramEvent_even _ _ _ _
  have ht := ((paired_single_lower i j x).mono (by linarith : 1 / 2 ≤ 1 - |x|)).marginal_variation
    (by norm_num) (abs_nonneg _) (single_euclideanBound i j x) zero_le_one
    hm hm hf hf hh isHermitian_zero hb he (fun _ _ ↦ by simpa using hb)
    rfl (by simp; linarith) hl hp (by simpa using h0) (by simpa using h1)
    (by simpa using h0) (by simpa using h0)
  simpa only [one_smul, add_zero, sq_abs, Fintype.card_fin] using ht.1
