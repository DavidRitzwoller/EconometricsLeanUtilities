import ELU.Probability.Gaussian.QuadraticForms.IndependentQuadratic

open ELU MeasureTheory ProbabilityTheory Matrix Real

-- The squared length of a standard Gaussian vector has variance twice
-- the dimension, including the empty index set.
example {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {μ : Measure Ω} {X : Ω → I → ℝ} (h : GaussianVector μ X 1) :
    Var[fun ω ↦ ∑ i, X ω i ^ 2; μ] = 2 * (Fintype.card I : ℝ) := by
  have hs : ∀ i j : I, (1 : Matrix I I ℝ) i j = (1 : Matrix I I ℝ) j i :=
    fun i j ↦ by simp [Matrix.one_apply, eq_comm]
  have he (x : I → ℝ) : quadraticValue (1 : Matrix I I ℝ) x = ∑ i, x i ^ 2 := by
    simp [quadraticValue, Matrix.one_apply, ite_mul, sq]
  simpa only [he, Matrix.one_mul, trace_one] using h.quadratic_variance 1 hs hs

-- An independent selector may retain or discard the entire form.
example {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → I → ℝ}
    (h : GaussianVector μ X 1) {Z : Ω → ℝ} (hz : Measurable Z) (hi : IndepFun Z X μ) :
    let A : ℝ → Matrix I I ℝ := fun z ↦ if 0 ≤ z then 1 else 0
    μ.real {ω | 2 * √(2 * (A (Z ω) * A (Z ω)).trace) <
      |quadraticValue (A (Z ω)) (X ω) - (A (Z ω)).trace|} ≤ 1 / 4 := by
  intro A
  have hs : ∀ i j : I, (1 : Matrix I I ℝ) i j = (1 : Matrix I I ℝ) j i :=
    fun i j ↦ by simp [Matrix.one_apply, eq_comm]
  have hm : ∀ i j, Measurable (fun z ↦ A z i j) := by
    intro i j
    have he (z : ℝ) : A z i j = if 0 ≤ z then (1 : Matrix I I ℝ) i j else 0 := by
      unfold A
      split <;> rfl
    simp only [he]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
  have ha : ∀ z i j, A z i j = A z j i := by
    intro z i j
    unfold A
    split
    · exact hs i j
    · rfl
  simpa only [Matrix.mul_one, show (2 : ℝ) ^ 2 = 4 by norm_num] using
    h.independent_quadratic_tail hz.aemeasurable hi A hm ha hs (by norm_num : (0 : ℝ) < 2)
