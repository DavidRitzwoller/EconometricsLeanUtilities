import ELU.Probability.Distributions.TailThreshold
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Set

-- Every statistic is a translate of the same Gaussian draw.
example (m : ℝ) (q : ℝ) (hq : 0 < q) :
    let S := {t : ℝ | 0 ≤ t ∧ ∀ i : Fin 3, (gaussianReal m 1).real {x | t ≤ x + i.val} ≤ q}
    S.Nonempty ∧ S = Ici (sInf S) := by
  have : NullSingletonClass (gaussianReal m 1) := nullSingletonClass_gaussianReal one_ne_zero
  apply ELU.upperTail_threshold_ray (μ := gaussianReal m 1)
    (fun (i : Fin 3) (x : ℝ) ↦ x + i.val) (fun _ ↦ by fun_prop) _ hq
  intro i a
  rw [ae_iff]
  refine measure_mono_null (t := {a - (i.val : ℝ)}) ?_ (measure_singleton _)
  intro x hx
  exact eq_sub_iff_add_eq.mpr (not_ne_iff.mp hx)
