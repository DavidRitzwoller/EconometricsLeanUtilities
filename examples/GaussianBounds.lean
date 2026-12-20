module

import ELU.Probability.GaussianConcentration
import ELU.Probability.GaussianVariance
import ELU.Probability.MartingaleMaximal

open ELU MeasureTheory ProbabilityTheory

-- The earlier observation is a shifted copy of the terminal Gaussian.
-- The perturbation is deterministic and has nonzero conditional mean.
example (x : ℝ) :
    (∫ y, 1 / (1 + ((x - (y + 1/1000))/(1/1000))^2) ∂gaussianReal 0 1) ≤ 9/25 := by
  let μ := gaussianReal 0 1
  let X := fun y : ℝ ↦ y + 1/1000
  have he : (fun y : ℝ ↦ (id y - X y)^2) = fun _ ↦ (1/1000 : ℝ)^2 := by
    funext y
    simp only [id_eq, X]
    ring
  have hb : ∀ t, |cdf (μ.map id) t - cdf (gaussianReal 0 1) t| ≤ 0 := by simp [μ]
  have hx : Measurable X := measurable_id'.add measurable_const
  have hu := gaussian_inverse_quadratic_cond le_rfl hx measurable_id hb x
    (by norm_num : (0:ℝ) < 1/1000) (by rw [he]; exact integrable_const _)
    (by rw [he,condExp_const le_rfl]; exact Filter.Eventually.of_forall fun _ ↦ by norm_num)
  exact hu.trans (by norm_num)

-- Matching a zero conditional variance adds no residual.
example (s : ℝ) :
    |∫ y, gaussianResidual s 1 0 (gaussianQuadratic 1 (s,1)) y ∂gaussianReal 0 0| ≤ 0 := by
  simpa using integral_gaussianResidual_bound (by norm_num : (0:ℝ) < 1)
    le_rfl (le_refl (0:ℝ)) s 0

-- A standard Gaussian increment, observed after a trivial initial history.
example :
    let μ := gaussianReal 0 1
    let X := fun _ : Fin 1 ↦ (id : ℝ → ℝ)
    μ[(fun w ↦ partialSumMax X Finset.univ w ^ 2) | ⊥] ≤ᵐ[μ]
      fun w ↦ 4 * μ[(fun w ↦ (∑ i, X i w)^2) | ⊥] w := by
  intro μ X
  let F := fun _ : Fin 1 ↦ (⊥ : MeasurableSpace ℝ)
  have h : PriorHistory X F :=
    ⟨fun _ ↦ bot_le, monotone_const, fun i j hij ↦ by omega⟩
  apply doob_maximal_second_cond (fun _ ↦ bot_le) (fun _ ↦ measurable_id) h
  · intro i
    exact memLp_id_gaussianReal' _ (by simp)
  · intro i
    simp [F,μ,condExp_bot,integral_id_gaussianReal]
