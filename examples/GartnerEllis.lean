import ELU.Literature.GartnerEllis.Theorem
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open ELU Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

example (T : Type*) (Ω : T → Type*) [∀ i, MeasurableSpace (Ω i)] :
    QuadraticGartnerEllis T Ω := quadraticGartnerEllis T Ω

-- For an arbitrary diverging speed, the unit upper tail of a normal law
-- of reciprocal variance has limiting normalized log probability -1/2.
example (v : ℕ → ℝ) (hv : Tendsto v atTop atTop) :
    Tendsto (fun i ↦ log ((gaussianReal 0 ((v i)⁻¹).toNNReal).real {x | 1 ≤ x}) / v i)
      atTop (𝓝 (-(1 / 2))) := by
  let μ := fun i ↦ gaussianReal 0 ((v i)⁻¹).toNNReal
  have h : ScaledCgf atTop μ (fun _ ↦ id) v (fun t ↦ t ^ 2 / 2) := by
    refine ⟨hv, fun t ↦ Eventually.of_forall fun i ↦ integrable_exp_mul_gaussianReal _, ?_⟩
    intro t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hv.eventually (eventually_gt_atTop 0)] with i hi
    unfold μ
    rw [cgf_gaussianReal HasLaw.id, Real.coe_toNNReal _ (inv_nonneg.mpr hi.le)]
    field_simp
    ring
  exact (quadraticGartnerEllis ℕ (fun _ ↦ ℝ) atTop μ (fun _ ↦ id) v (fun _ ↦ measurable_id) h).2.1
