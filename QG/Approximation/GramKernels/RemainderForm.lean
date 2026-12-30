import QG.Approximation.GramKernels.PairingForms

/-! Control the inactive quadratic coefficient by the norms of the two omitted slots. All cross terms with retained slices vanish exactly. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
namespace QG.Approximation
open ScalarModel QG.Spectral

variable {h : ℝ} {V : ActivePlane} {a b : Label} {ε : ℝ}

theorem pairL2_flat {z w : Label} {i j : Label → Slice}
    (hi : ∀ z, ‖inL2 (i z)‖ ≤ ‖pairL2 z‖) (hj : ∀ z, ‖inL2 (j z)‖ ≤ ‖pairL2 z‖) :
    ‖(flat (i z) (j w) : ℂ)‖ ≤ ‖pairL2 z‖ * ‖pairL2 w‖ := by
  rw [flat_eq_inner,Complex.norm_real]
  exact (norm_inner_le_norm ..).trans (mul_le_mul (hi z) (hj w) (norm_nonneg _) (norm_nonneg _))

theorem fullForm_bound (hh : 0 < h) (a b : Label) :
    ‖fullForm h a b‖ ≤ temp h * (4 * (‖pairL2 a‖ * ‖pairL2 b‖)) := by
  have hq (z : Label) : ‖inL2 z.1‖ ≤ ‖pairL2 z‖ := le_max_left ..
  have hp (z : Label) : ‖inL2 z.2‖ ≤ ‖pairL2 z‖ := le_max_right ..
  have ht := temp_pos hh
  rw [fullForm_eq,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg ht.le]
  unfold sigma
  rw [Complex.ofReal_add,Complex.ofReal_sub]
  apply mul_le_mul_of_nonneg_left _ ht.le
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul]
  refine (add_le_add ((norm_add_le ..).trans
    (add_le_add (pairL2_flat hq hq) (pairL2_flat hp hp)))
    ((norm_sub_le ..).trans (add_le_add (pairL2_flat hq hp) (pairL2_flat hp hq)))).trans_eq ?_
  ring

theorem ActivePlane.left_zero (V : ActivePlane) (h : ℝ) (a b : Label) :
    fullForm h (V.pr a) (b-V.pr b) = 0 := by
  have he (z w : Slice) : flat (V.project z) (w-V.project w) = 0 :=
    (flat_eq_inner ..).trans (V.residual w (V.project_mem z))
  rw [fullForm_eq]
  change -(temp h : ℂ) * (↑(flat (V.project a.1) (b.1-V.project b.1) +
    flat (V.project a.2) (b.2-V.project b.2)) +
    Complex.I * ↑(flat (V.project a.1) (b.2-V.project b.2) -
    flat (V.project a.2) (b.1-V.project b.1))) = _
  simp [he]

theorem ActivePlane.right_zero (V : ActivePlane) (h : ℝ) (a b : Label) :
    fullForm h (a-V.pr a) (V.pr b) = 0 := by
  have he (z w : Slice) : flat (z-V.project z) (V.project w) = 0 := by
    rw [flat_eq_inner,real_inner_comm]
    exact V.residual z (V.project_mem w)
  rw [fullForm_eq]
  change -(temp h : ℂ) * (↑(flat (a.1-V.project a.1) (V.project b.1) +
    flat (a.2-V.project a.2) (V.project b.2)) +
    Complex.I * ↑(flat (a.1-V.project a.1) (V.project b.2) -
    flat (a.2-V.project a.2) (V.project b.1))) = _
  simp [he]

theorem ActivePlane.split_form (V : ActivePlane) (h : ℝ) (a b : Label) :
    fullForm h a b = activeForm h V a b + fullForm h (a-V.pr a) (b-V.pr b) := by
  have h₁ := V.left_zero h a b
  have h₂ := V.right_zero h a b
  rw [activeForm_eq]
  simp only [map_sub,LinearMap.sub_apply] at h₁ h₂ ⊢
  linear_combination h₁ + h₂

end QG.Approximation
