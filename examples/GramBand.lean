import ELU.Probability.Gaussian.GramMatrices.Tails.GramBand

open MeasureTheory ProbabilityTheory Matrix Real ELU

-- A random direction independent of isotropic Gaussian noise.
-- Only its lower norm tail enters the bound. No distributional
-- condition is imposed on the direction itself.
example {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {μ : Measure Ω} {X Y : Ω → I → ℝ} (hx : AEMeasurable X μ)
    (hy : GaussianVector μ Y 1) (hi : IndepFun X Y μ)
    (δ : ℝ) {w : ℝ} (hw : 0 < w) :
    μ.real {ω | |(|X ω ⬝ᵥ Y ω| - δ)| ≤ w} ≤
      μ.real {ω | δ ≤ |X ω ⬝ᵥ Y ω|} / 2 + 90 * w ^ 2 +
        μ.real {ω | X ω ⬝ᵥ X ω ≤ 1} := by
  let S := {x : I → ℝ | x ⬝ᵥ x ≤ 1}
  have hs : MeasurableSet S := measurableSet_le (by unfold dotProduct; fun_prop) measurable_const
  have ht := hy.random_linear_band hx hi (u := id) measurable_id
    (m := fun _ ↦ 0) measurable_const hs δ hw (α := 1 / 4) (by norm_num)
    (q := 3 * w) (by positivity) (fun x hn ↦ by
      have hp : 1 < x ⬝ᵥ x := not_le.mp hn
      simp only [id_eq, one_mulVec]
      exact ⟨by linarith, le_mul_of_one_le_right (by positivity) (one_le_sqrt.mpr hp.le)⟩)
  simp only [id_eq, zero_add] at ht
  refine ht.trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
    (by ring)
