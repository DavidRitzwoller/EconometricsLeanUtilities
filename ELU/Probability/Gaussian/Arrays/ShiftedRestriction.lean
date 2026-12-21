/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.ShiftedArray

/-!
# Row selection in a Gaussian array with column-specific means
-/

@[expose] public section
open MeasureTheory Matrix
namespace ELU

variable {I K D : Type*}

def selectRows (f : K → I) (y : D → I → ℝ) (d : D) (k : K) := y d (f k)

theorem measurable_selectRows (f : K → I) :
    Measurable (selectRows (D := D) f) := by
  unfold selectRows
  fun_prop

variable [Fintype I] [Fintype K] [Fintype D] [DecidableEq I] [DecidableEq K]
  {A : Matrix I I ℝ}

theorem shiftedArrayLaw_restrict (ha : A.PosSemidef) (m : D → ℝ) (f : K → I) :
    (shiftedArrayLaw A m).map (selectRows f) = shiftedArrayLaw (A.submatrix f f) m := by
  classical
  have h : (centeredArrayLaw D A).map (selectRows f) = centeredArrayLaw D (A.submatrix f f) :=
    ((gaussianArray_id D ha).restrictRows f).law (ha.submatrix f)
  rw [shiftedArrayLaw, shiftedArrayLaw, ← h,
    Measure.map_map (measurable_selectRows f) (by fun_prop),
    Measure.map_map (by fun_prop) (measurable_selectRows f)]
  rfl

theorem shiftedArrayLaw_restrict_real (ha : A.PosSemidef) (m : D → ℝ) (f : K → I)
    {E : Set (D → K → ℝ)} (he : MeasurableSet E) :
    (shiftedArrayLaw (A.submatrix f f) m).real E =
      (shiftedArrayLaw A m).real (selectRows f ⁻¹' E) := by
  rw [← shiftedArrayLaw_restrict ha, measureReal_def,
    Measure.map_apply (measurable_selectRows f) he]
  rfl

end ELU
