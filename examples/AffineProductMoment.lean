import ELU.Probability.Moments.AffineProductMoment

open MeasureTheory ProbabilityTheory ELU Finset

-- Fully dependent factors. The random weight is the same draw.
example (n : ℕ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, x * (x + t * x) ^ n ∂gaussianReal 0 1)
      (n * ∫ x, x * x * x ^ (n - 1) ∂gaussianReal 0 1) 0 := by
  have hx : AllMoments (gaussianReal 0 1) (fun x ↦ x) :=
    allMoments_gaussian IsGaussian.hasGaussianLaw_id
  simpa [card_erase_of_mem] using hasDerivAt_affine_product_moment
    (U := fun _ : Fin n ↦ fun x ↦ x) (V := fun _ : Fin n ↦ fun x ↦ x)
    (fun _ ↦ hx) (fun _ ↦ hx) hx univ
