import ELU.Probability.IndicatorMatrix
import ELU.Probability.BlockReplacement

open ELU MeasureTheory ProbabilityTheory Matrix

-- A random subset of the coordinates of a standard Gaussian vector.
-- Conditional on the mask, the sum of selected squares has mean
-- equal to its number of selected entries.
example {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {μ : Measure Ω} {X : Ω → I → ℝ} (h : GaussianVector μ X 1)
    (a : Ω → I → ℝ) (hm : ∀ i, Measurable (fun ω ↦ a ω i))
    (hb : ∀ ω i, a ω i = 0 ∨ a ω i = 1)
    (hi : IndepFun X (fun ω ↦ diagonal (a ω)) μ) :
    (∫ ω, ∑ i, a ω i * (X ω i ^ 2) ∂μ) = ∫ ω, ∑ i, a ω i ∂μ := by
  have ha : MatrixChoice (fun ω ↦ diagonal (a ω)) := by
    refine matrixChoice_binary (r := 1) ?_ ?_ ?_
    · intro i j
      by_cases hij : i = j
      · simpa only [hij, diagonal_apply_eq] using hm j
      simp only [diagonal_apply_ne _ hij]
      exact measurable_const
    · intro ω i j
      exact (isHermitian_diagonal (a ω)).apply j i
    · intro ω i j
      by_cases hij : i = j
      · simpa [hij] using hb ω j
      exact Or.inl (diagonal_apply_ne _ hij)
  simpa [quadraticValue, diagonal_apply, ite_mul, sq] using
    ha.quadratic_mean h Matrix.PosSemidef.one hi
