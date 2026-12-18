module

import ELU.Probability.ConditionalTransfer
import Mathlib.Probability.HasCondDistrib

/-! A shifted Gaussian with a vanishing deterministic error and constant information. -/

open ELU MeasureTheory ProbabilityTheory Filter
open scoped Topology

example (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) :
    ArrayConditionalGaussianApproximation (fun _ ↦ gaussianReal 0 1)
      (fun n x ↦ x + b n) (fun _ _ ↦ ()) := by
  let G := gaussianReal 0 1
  let Z : ℝ → Unit := fun _ ↦ ()
  have hz : Measurable Z := measurable_const
  have hk : condDistrib id Z G =ᵐ[G.map Z] Kernel.const Unit G := by
    have h := (indepFun_iff_condDistrib_ae_eq_const hz.aemeasurable
      (measurable_id.aemeasurable (μ := G))).mp (indepFun_const_left () id)
    simpa only [Measure.map_id] using h
  have hy : ArrayConditionalGaussianApproximation (fun _ ↦ G) (fun _ ↦ id) (fun _ ↦ Z) := by
    apply (array_conditional_gaussian_iff_tails _ _ _ (fun _ ↦ measurable_id)
      (fun _ ↦ hz)).mpr
    intro ε he
    apply tendsto_const_nhds.congr'
    apply Eventually.of_forall
    intro n
    symm
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_of_ae_map hz.aemeasurable hk] with x hx
    change ¬ε ≤ kernelCdfDistance (condDistrib id Z G) G (Z x)
    unfold kernelCdfDistance
    rw [hx]
    change ¬ε ≤ kernelCdfDistance (Kernel.const Unit G) G (Z x)
    rw [kernelCdfDistance_const_self]
    exact not_le.mpr he
  apply array_conditional_gaussian_transfer hy (fun n ↦ measurable_id.add measurable_const)
  simpa only [Pi.add_apply, id, add_sub_cancel_left]
    using array_tendsto_zero_const (fun _ ↦ G) b hb
