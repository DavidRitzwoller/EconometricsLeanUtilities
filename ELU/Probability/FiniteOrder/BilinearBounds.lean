/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FiniteOrder.SeparateBilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Absolute-moment bounds for finite bilinear sums

The estimates retain integrability alongside the numerical bound.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω}

/-- An absolute-moment bound with its integrability certificate. -/
def Bound (μ : Measure Ω) (Z : Ω → ℝ) (c : ℝ) : Prop :=
  Integrable Z μ ∧ (∫ w, |Z w| ∂μ) ≤ c

variable {X Y : Ω → ℝ} {c d : ℝ}

theorem Bound.mono (hx : Bound μ X c) (hc : c ≤ d) : Bound μ X d := ⟨hx.1,hx.2.trans hc⟩

theorem Bound.congr (hx : Bound μ X c) (he : X =ᵐ[μ] Y) : Bound μ Y c :=
  ⟨hx.1.congr he,(integral_congr_ae (he.symm.mono fun _ e ↦ congrArg abs e)).trans_le hx.2⟩

theorem Bound.add (hx : Bound μ X c) (hy : Bound μ Y d) : Bound μ (X + Y) (c + d) := by
  refine ⟨hx.1.add hy.1,(integral_mono (hx.1.add hy.1).abs (hx.1.abs.add hy.1.abs)
    (fun _ ↦ abs_add_le _ _)).trans ?_⟩
  rw [integral_add' hx.1.abs hy.1.abs]
  exact add_le_add hx.2 hy.2

theorem Bound.smul (hx : Bound μ X c) (a : ℝ) : Bound μ (a • X) (|a| * c) := by
  refine ⟨hx.1.smul _,?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)

theorem Bound.sum {α : Type*} (s : Finset α) {f : α → Ω → ℝ} {b : α → ℝ}
    (hf : ∀ i ∈ s, Bound μ (f i) (b i)) :
    Bound μ (fun w ↦ ∑ i ∈ s, f i w) (∑ i ∈ s, b i) := by
  have hi := integrable_finsetSum s fun i h ↦ (hf i h).1
  refine ⟨hi,(integral_mono hi.abs (integrable_finsetSum s fun i h ↦ (hf i h).1.abs)
    (fun _ ↦ abs_sum_le_sum_abs _ _)).trans ?_⟩
  rw [integral_finsetSum _ fun i h ↦ (hf i h).1.abs]
  exact sum_le_sum fun i h ↦ (hf i h).2

variable [Fintype ι] {K : ι → ι → ℝ} {m : ℝ}

/-- A product of two arrays whose entries may depend on both indices. -/
noncomputable def paired (K : ι → ι → ℝ) (A B : ι → ι → Ω → ℝ) (w : Ω) :=
  ∑ i, ∑ j, K i j * A i j w * B j i w

omit mΩ in
theorem paired_symm (hk : Weights K m) (A B : ι → ι → Ω → ℝ) :
    paired K A B = paired K B A := by
  ext w
  unfold paired
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [hk.symm j i]
  ring

omit mΩ in
theorem form_symm (hk : Weights K m) (F G : ι → Ω → ℝ) :
    form K F G = form K G F := paired_symm hk (fun i _ ↦ F i) (fun j _ ↦ G j)

theorem paired_bound (hk : Weights K m) {A B : ι → ι → Ω → ℝ}
    (hf : ∀ i j, MemLp (A i j) 2 μ) (hg : ∀ i j, MemLp (B i j) 2 μ) :
    Bound μ (paired K A B)
      (√(∑ i, ∑ j, |K i j| * mass μ (A i j)) * √(∑ j, ∑ i, |K j i| * mass μ (B j i))) := by
  have he (p : ι × ι) := (show Bound μ (A p.1 p.2 * B p.2 p.1)
      (√(mass μ (A p.1 p.2)) * √(mass μ (B p.2 p.1))) from
    ⟨(hf _ _).integrable_mul (hg _ _),integral_abs_mul (hf _ _) (hg _ _)⟩).smul (K p.1 p.2)
  have ht := Bound.sum univ (fun p _ ↦ he p)
  simp only [Fintype.sum_prod_type,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,← mul_assoc] at ht
  refine ht.mono ?_
  let f := fun p : ι × ι ↦ |K p.1 p.2| * mass μ (A p.1 p.2)
  let g := fun p : ι × ι ↦ |K p.2 p.1| * mass μ (B p.2 p.1)
  have hh := Real.sum_sqrt_mul_sqrt_le univ
    (show ∀ p, 0 ≤ f p from fun _ ↦ mul_nonneg (abs_nonneg _) (mass_nn _ _))
    (show ∀ p, 0 ≤ g p from fun _ ↦ mul_nonneg (abs_nonneg _) (mass_nn _ _))
  simp only [Fintype.sum_prod_type,f,g] at hh
  rw [sum_comm (f := fun j i ↦ |K j i| * mass μ (B j i))]
  refine le_trans (le_of_eq ?_) hh
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [hk.symm j i,Real.sqrt_mul (abs_nonneg _),Real.sqrt_mul (abs_nonneg _)]
  nlinarith only [congrArg (fun x ↦ x * √(mass μ (A i j)) * √(mass μ (B j i)))
    (Real.sq_sqrt (abs_nonneg (K i j)))]

theorem dot_bound {F G : ι → Ω → ℝ} (hf : ∀ i, MemLp (F i) 2 μ)
    (hg : ∀ i, MemLp (G i) 2 μ) :
    Bound μ (fun w ↦ ∑ i, F i w * G i w) (√(energy μ F) * √(energy μ G)) :=
  ⟨integrable_finsetSum _ fun i _ ↦ (hf i).integrable_mul (hg i),integral_abs_dot hf hg⟩

theorem root_mono {a b c d : ℝ} (ha : a ≤ b) (hc : c ≤ d) :
    √a * √c ≤ √b * √d :=
  mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hc)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end ELU.FiniteOrder
