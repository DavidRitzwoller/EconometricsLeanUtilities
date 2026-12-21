import ELU.Literature.BerryEsseen.Theorem
import ELU.Probability.Gaussian.Arrays.GaussianProduct
import Mathlib.Tactic.NormNum

open ELU MeasureTheory ProbabilityTheory Real

example : ∃ C : ℝ, 0 < C ∧ BerryEsseen C := berryEsseen

-- Independent standard normal observations. The right side uses the
-- third absolute moment of a single observation and the sample size.
example : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ x : ℝ,
    let ν := gaussianReal 0 1
    let μ := Measure.pi (fun _ : Fin m ↦ ν)
    |cdf (μ.map (fun y ↦ (∑ i, y i) / √m)) x - cdf ν x| ≤
      C * (m * ∫ y, |y| ^ 3 ∂ν) / (√m) ^ 3 := by
  obtain ⟨C, hC, h⟩ := berryEsseen.{0}
  refine ⟨C, hC, ?_⟩
  intro m hm x
  let ν := gaussianReal 0 1
  let P := fun _ : Fin m ↦ ν
  let μ := Measure.pi P
  let X := fun (i : Fin m) (y : Fin m → ℝ) ↦ y i
  have hi : iIndepFun X μ :=
    iIndepFun_pi (μ := P) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have h3 (i : Fin m) : MemLp (X i) 3 μ :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 3 (by simp)).comp_measurePreserving
      (measurePreserving_eval P i)
  have h0 (i : Fin m) : (∫ y, X i y ∂μ) = 0 := by
    unfold μ X
    rw [integral_eval]
    exact integral_id_gaussianReal
  have hv (i : Fin m) : (∫ y, X i y ^ 2 ∂μ) = 1 := by
    unfold X μ
    rw [integral_comp_eval (μ := P) (f := fun z : ℝ ↦ z ^ 2) (i := i) (by fun_prop)]
    have ht := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at ht
    simpa only [sub_zero, NNReal.coe_one] using ht
  have hr (i : Fin m) : (∫ y, |X i y| ^ 3 ∂μ) = ∫ y, |y| ^ 3 ∂ν :=
    integral_comp_eval (μ := P) (f := fun z : ℝ ↦ |z| ^ 3) (i := i) (by fun_prop)
  have ht := h μ X hi h3 h0
  simp only [hv, hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at ht
  exact ht (by positivity) x
