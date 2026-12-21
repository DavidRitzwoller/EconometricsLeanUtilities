import ELU.Probability.IndicatorMatrix
import ELU.Probability.QuadraticMixture
import ELU.Probability.ContrastLoss
import ELU.Probability.GridMoment

open MeasureTheory ProbabilityTheory Matrix ELU

-- A random subset with fixed size contributes no extra variance
-- from fluctuations in the conditional mean.
example {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {μ : Measure Ω} {X : Ω → I → ℝ} (h : GaussianVector μ X 1)
    {a : Ω → I → ℝ} (ha : MatrixChoice (fun ω ↦ diagonal (a ω)))
    (hi : IndepFun X (fun ω ↦ diagonal (a ω)) μ)
    (hb : ∀ ω i, a ω i = 0 ∨ a ω i = 1) {k : ℝ}
    (hk : ∀ ω, ∑ i, a ω i = k) :
    Var[fun ω ↦ quadraticValue (diagonal (a ω)) (X ω); μ] = 2 * k := by
  have := h.joint.isProbabilityMeasure
  have he (ω) : diagonal (a ω) * diagonal (a ω) = diagonal (a ω) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rcases hb ω i with ht | ht <;> simp [ht]
  rw [ha.variance_decomposition h Matrix.PosSemidef.one hi]
  simp only [quadraticVariance, Matrix.mul_one, he, trace_diagonal, hk]
  simp [variance_eq_integral measurable_const.aemeasurable]

-- All contrasts can be dependent. For instance, the same common
-- random shock can be present in each of the auxiliary estimates.
example {m : ℕ} (hm : 0 < m) (x y : ℝ) (q : Fin m → ℝ) (hq : ∀ i, 1 / 2 ≤ q i) :
    (|y| + weightedRMS q (fun _ ↦ x - y)) ^ 2 ≤ 8 * x ^ 2 + 10 * y ^ 2 := by
  refine (contrastLoss_bound hm (by norm_num) hq (fun _ ↦ x) y y).trans_eq ?_
  rw [contrastLoss, sampleMean_const hm]
  ring
