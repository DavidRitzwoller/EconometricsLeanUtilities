import ELU.Asymptotics.ModerateDeviations.WeightedGramModerate
import ELU.Probability.Gaussian.Arrays.GaussianProduct

open ELU MeasureTheory ProbabilityTheory Real Filter
open scoped Topology

namespace GaussianSquares

noncomputable abbrev P (n : ℕ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)

def G (n : ℕ) (ω : Fin n → ℝ) (j : Fin n) (_ : Fin 1) : ℝ := ω j

theorem model (n : ℕ) : GaussianArray (P n) (G n) 1 1 := by
  have : IsGaussian (P n) := isGaussian_pi _
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun _ ↦
      ContinuousLinearMap.proj j
  refine ⟨(IsGaussian.hasGaussianLaw_id (μ := P n)).map L, ?_, ?_⟩
  · intro j i
    unfold G P
    rw [integral_eval, integral_id_gaussianReal]
  · intro j l i k
    simp [G, P, covariance_standardGaussian_pi, Matrix.one_apply, Subsingleton.elim i k]

-- The sample second moment of n independent standard normals has
-- center 1 and scale √2 √n / n. This is a diagonal Gram entry.
example (u : ℕ → ℝ) (hu : Tendsto u atTop atTop)
    (hud : Tendsto (fun n ↦ u n / √(n : ℝ)) atTop (𝓝 0)) :
    ModerateTails atTop P
      (fun n ω ↦ ((∑ j, ω j ^ 2) / n - 1) / (√2 * √(n : ℝ) / n)) u := by
  let w := fun n (_ : Fin n) ↦ (1 : ℝ)
  let X := fun n (ω : Fin n → ℝ) ↦ (∑ j, ω j ^ 2) / n
  refine (moderateTails_gram (d := id) (G := G) (X := X) (w := w) (ρ := fun _ ↦ 1)
    (ψ := fun _ ↦ 1) (i := fun _ ↦ 0) (k := fun _ ↦ 0) (K := 1)
    model (by intros; simp [w, G, X, sq]) hu hud ?_).congr ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp [w, hn, abs_of_nonneg (Real.sqrt_nonneg _)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (n : ℝ) ≠ 0 := by positivity
    funext ω
    simp [X, gramScale, gramCenter, w, hp, one_add_one_eq_two]

end GaussianSquares
