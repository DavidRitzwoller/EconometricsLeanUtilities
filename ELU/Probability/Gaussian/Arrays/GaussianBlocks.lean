/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianArray
import Mathlib.Tactic.FinCases

/-!
# Independent row blocks of a Gaussian array
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace ELU

variable {Ω I J U V : Type*} [MeasurableSpace Ω] [Finite I] [Finite J]
  {μ : Measure Ω} {X : Ω → J → I → ℝ} {A : Matrix I I ℝ} {B : Matrix J J ℝ}

/-- Row blocks with vanishing cross entries are independent, including
all the columns within each block. Repeated row indices are allowed. -/
theorem GaussianArray.indep_rows [Finite U] [Finite V] (h : GaussianArray μ X A B)
    (u : U → I) (v : V → I) (hz : ∀ i k, A (u i) (v k) = 0) :
    IndepFun (fun ω ↦ fun p : J × U ↦ X ω p.1 (u p.2))
      (fun ω ↦ fun q : J × V ↦ X ω q.1 (v q.2)) μ := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let := Fintype.ofFinite U
  let := Fintype.ofFinite V
  let L (j : J) (i : I) : (J → I → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj j)
  have hg : HasGaussianLaw (fun ω ↦
      (fun p : J × U ↦ X ω p.1 (u p.2), fun q : J × V ↦ X ω q.1 (v q.2))) μ :=
    h.joint.map ((ContinuousLinearMap.pi fun p : J × U ↦ L p.1 (u p.2)).prod
      (ContinuousLinearMap.pi fun q : J × V ↦ L q.1 (v q.2)))
  apply hg.indepFun_of_covariance_eval
  intro p q
  rw [h.cov, hz, zero_mul]

/-- The two within-pair inner products use independent row blocks when
each of the four cross entries vanishes. -/
theorem GaussianArray.indep_gram [Fintype J] (h : GaussianArray μ X A B)
    (i j k l : I) (hik : A i k = 0) (hil : A i l = 0)
    (hjk : A j k = 0) (hjl : A j l = 0) :
    IndepFun (fun ω ↦ ∑ a, X ω a i * X ω a j) (fun ω ↦ ∑ a, X ω a k * X ω a l) μ := by
  have hi := h.indep_rows ![i,j] ![k,l] (by
    intro p q
    fin_cases p <;> fin_cases q
    · exact hik
    · exact hil
    · exact hjk
    · exact hjl)
  let f (z : J × Fin 2 → ℝ) := ∑ a, z (a,0) * z (a,1)
  have hf : Measurable f := by unfold f; fun_prop
  exact hi.comp hf hf

end ELU
