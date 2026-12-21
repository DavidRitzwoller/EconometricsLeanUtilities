import ELU.Statistics.Regression.GaussianBlockRegression

open ELU MeasureTheory ProbabilityTheory

-- In a three-outcome panel compare the residual sum of squares for
-- outcome 2 before and after adding outcome 1 to the regression on 0.
-- The difference is independent of the full trajectory of outcome 0.
example {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    {X : Ω → Fin 3 → I → ℝ} {A : Matrix I I ℝ} {B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : GaussianArray μ X A B) (hb : B.PosDef) (h0 : B 0 0 = 1) :
    IndepFun (fun ω ↦ ∑ i, (X ω 2 i - B 0 2 * X ω 0 i) ^ 2 -
      ∑ i, (blockResidual B (Fin.castSuccEmb (n := 2)) (X ω) 2 i) ^ 2)
      (fun ω ↦ X ω 0) μ := by
  have hi := h.indep_nested_regressions hb (Fin.castSuccEmb (n := 2)) (singletonBlock 0)
    (fun _ ↦ ⟨0,rfl⟩)
  let f (z : (Fin 3 → I → ℝ) × (Fin 3 → I → ℝ)) :=
    (∑ i, z.1 2 i ^ 2) - ∑ i, z.2 2 i ^ 2
  have ht := hi.comp (show Measurable f by unfold f; fun_prop) (measurable_pi_apply 0)
  simpa only [Function.comp_def, f, blockResidual_singleton hb.isHermitian 0 h0,
    regressCols, id_eq] using! ht
