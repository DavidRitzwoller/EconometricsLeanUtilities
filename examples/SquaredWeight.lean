import ELU.Probability.Gaussian.Moments.GaussianProductFourth
import ELU.Probability.Moments.SquaredWeight

open ELU MeasureTheory

-- Eighth moments control even the repeated-coordinate case with
-- an arbitrary dependent nonnegative perturbation.
example {Ω I : Type*} [MeasurableSpace Ω] [Finite I] {μ : Measure Ω}
    {X : Ω → I → ℝ} {R : Ω → ℝ} {A : Matrix I I ℝ} {B : ℝ}
    (h : GaussianVector μ X A) (hd : ∀ i, A i i ≤ 1)
    (hr : AllMoments μ R) (h0 : ∀ ω, 0 ≤ R ω) (hb : lpNorm R 8 μ ≤ B) (i : I) :
    (∫ ω, X ω i ^ 4 * R ω ^ 4 ∂μ) ≤ 16 * B ^ 4 := by
  have := h.joint.isProbabilityMeasure
  have hx := allMoments_gaussian (h.joint.eval i)
  have ht := h.product_fourth_norm zero_le_one (by simpa using hd) i i
  have he := squared_weight_power_le (hx.mul hx) hr h0 (by decide : 0 < 4)
    ht (by norm_num; exact hb)
  norm_num [← sq, ← pow_mul] at he
  exact he
