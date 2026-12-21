import ELU.Asymptotics.NormalApproximation.CubicSmoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open ELU MeasureTheory ProbabilityTheory Real Set

-- Apply Fourier smoothing to a distribution with a unit atom at zero.
-- The positive-frequency envelope is constant on the cutoff interval.
example : ∃ a : ℝ, 0 < a ∧ ∀ T : ℝ, 0 < T → ∀ x : ℝ,
    |cdf (Measure.dirac (0 : ℝ)) x - cdf (gaussianReal 0 1) x| ≤
      T ^ 2 / fejerMass + 16 * (a / T) := by
  obtain ⟨a, ha, h⟩ := gaussian_fourier_smoothing
  refine ⟨a, ha, ?_⟩
  intro T ht x
  let g := (Ioc 0 T).indicator (fun _ ↦ T / 2)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (by finiteness))
  have hn (t : ℝ) : 0 ≤ g t := by
    unfold g
    rw [Set.indicator]
    split <;> positivity
  refine (h _ (integrable_dirac (by simp)) ht hg hn ?_ x).trans_eq ?_
  · intro t hu
    have he : charFun (gaussianReal 0 1) t = (exp (-(t ^ 2 / 2)) : ℂ) := by
      rw [charFun_gaussianReal, Complex.ofReal_exp]
      push_cast
      congr 1
      ring
    have hp : exp (-(t ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hd : charFun (Measure.dirac (0 : ℝ)) t = 1 := by simp
    rw [hd, he, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hp), show g t = T / 2 from Set.indicator_of_mem hu _]
    linarith [Real.add_one_le_exp (-(t ^ 2 / 2)), mul_le_mul_of_nonneg_left hu.2 hu.1.le]
  · unfold g
    rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, Real.volume_real_Ioc_of_le ht.le]
    ring
