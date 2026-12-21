import ELU.Literature.Janson.Theorem

open ELU MeasureTheory
open scoped RealInnerProductSpace

example (Ω I J : Type*) [MeasurableSpace Ω] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] : GaussianChaosTransfer Ω I J :=
  gaussian_chaos_transfer Ω I J

-- Coincident inputs have singular joint covariance. The transfer formula
-- recovers the full scalar product, including nonzero means.
example {I : Type*} [Fintype I] [DecidableEq I] (f g : WhiteL2 I) :
    HasSum (fun m ↦ ⟪gaussianCoeff I m f,
      tensorPowerMap (1 : Matrix I I ℝ) m (gaussianCoeff I m g)⟫) ⟪f, g⟫ := by
  have h := (gaussian_chaos_transfer _ I I (standardCoupling_self I) f g).2.2.1
  rw [LinearIsometry.inner_map_map] at h
  exact h
