import ELU.Statistics.Covariance.ResidualGramTail

open ELU Matrix MeasureTheory ProbabilityTheory

-- Compare a Gram diagonal entry before and after removing any two
-- coordinates. The dimension is otherwise arbitrary.
example {Ω I : Type*} [MeasurableSpace Ω] [Finite I] {d : ℕ}
    {μ : Measure Ω} {X : Ω → Fin (d+2) → I → ℝ}
    {A : Matrix I I ℝ} (h : GaussianArray μ X A 1)
    (e : Fin 2 ↪ Fin (d+2)) (i : I) (hi : A i i = 1) {L : ℝ} (hL : 0 ≤ L) :
    μ.real {ω | 24 * L < |(∑ j, blockResidual 1 e (X ω) j i ^ 2) -
      ∑ j, X ω j i ^ 2|} ≤ 16 * Real.exp (-L) := by
  have he (x : Fin (d+2) → ℝ) :
      (∑ j, ∑ l, x j * (1 : Matrix (Fin (d+2)) (Fin (d+2)) ℝ) j l * x l) =
        1 * ∑ j, x j ^ 2 := by
    simp [Matrix.one_apply, mul_ite, ite_mul, sq]
  have hb := h.residual_gram_tail e i i hi hi Matrix.PosDef.one (fun j ↦ one_apply_eq _)
    zero_lt_one zero_le_one (fun x ↦ (he x).ge) (fun x ↦ (he x).le) hL
  norm_num [Fintype.card_fin, gramChangeConstant, sq] at hb ⊢
  exact hb
