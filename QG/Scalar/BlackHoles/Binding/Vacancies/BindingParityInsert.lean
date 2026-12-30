import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign

/-! The two physical scalar parities split a reducing source. An isometry
on each parity, with the same sign at its output, joins to an isometry. -/

noncomputable section

open QG.ScalarModel ContinuousLinearMap Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.BindingParityInsert

variable {H : Hilbert} {hbar : ℝ} {F : Fock H hbar} (T : Symmetries F)
  (Q : Submodule ℂ H.E)

/-- Intersect a physical source with one scalar-sign eigenspace. -/
def piece (even : Bool) : Submodule ℂ H.E :=
  Q ⊓ (unitaryOp T.sign - RowSign.eigenvalue even • 1).toLinearMap.ker

theorem mem_piece (even : Bool) {v : H.E} :
    v ∈ piece T Q even ↔ v ∈ Q ∧ T.sign v = RowSign.eigenvalue even • v := by
  change v ∈ Q ∧ (T.sign v - RowSign.eigenvalue even • v = 0) ↔ _
  rw [sub_eq_zero]

theorem piece_le (even : Bool) : piece T Q even ≤ Q :=
  inf_le_left

theorem piece_eigen {even : Bool} (v : piece T Q even) :
    T.sign v.val = RowSign.eigenvalue even • v.val :=
  ((mem_piece T Q even).mp v.property).2

variable (preserves : MapsTo T.sign Q Q)

/-- The parity projections restrict to the source whenever the sign does. -/
def coordinate (even : Bool) : Q →ₗ[ℂ] piece T Q even where
  toFun v := ⟨RowSign.parity T even v.val, (mem_piece T Q even).mpr
    ⟨by
      rw [RowSign.parity_apply]
      exact Q.smul_mem _ (Q.add_mem v.property (Q.smul_mem _ (preserves v.property))),
      RowSign.parity_eigen T even v.val⟩⟩
  map_add' v w := Subtype.ext ((RowSign.parity T even).map_add v.val w.val)
  map_smul' a v := Subtype.ext ((RowSign.parity T even).map_smul a v.val)

theorem coordinate_apply (even : Bool) (v : Q) :
    (coordinate T Q preserves even v).val = RowSign.parity T even v.val := rfl

theorem sum_coordinate (v : Q) :
    (coordinate T Q preserves false v).val + (coordinate T Q preserves true v).val = v.val :=
  congrArg (fun P : Op H => P v.val) (RowSign.parity_sum T)

/-- Opposite sign eigenvectors in the physical Fock space are orthogonal. -/
theorem eigen_orthogonal {v w : H.E} (hv : T.sign v = -v) (hw : T.sign w = w) :
    ⟪v, w⟫_ℂ = 0 := by
  have h := T.sign.inner_map_map v w
  rw [hv, hw, inner_neg_left] at h
  linear_combination -h / 2

private theorem coordinates_orthogonal (v : Q) :
    ⟪(coordinate T Q preserves false v).val, (coordinate T Q preserves true v).val⟫_ℂ = 0 := by
  apply eigen_orthogonal T
  · simpa only [RowSign.eigenvalue, Bool.false_eq_true, ite_false, neg_one_smul] using
      piece_eigen T Q (coordinate T Q preserves false v)
  · simpa only [RowSign.eigenvalue, ite_true, one_smul] using
      piece_eigen T Q (coordinate T Q preserves true v)

variable (E : ∀ even : Bool, piece T Q even →ₗᵢ[ℂ] H.E)
  (hE : ∀ even (v : piece T Q even), T.sign (E even v) = RowSign.eigenvalue even • E even v)

include hE in
/-- Join the orthogonal physical five- and six-particle insertions. -/
def assemble : Q →ₗᵢ[ℂ] H.E where
  toLinearMap := (E false).toLinearMap.comp (coordinate T Q preserves false) +
    (E true).toLinearMap.comp (coordinate T Q preserves true)
  norm_map' v := by
    let v₀ := coordinate T Q preserves false v
    let v₁ := coordinate T Q preserves true v
    have hTarget : ⟪E false v₀, E true v₁⟫_ℂ = 0 := by
      apply eigen_orthogonal T
      · simpa only [RowSign.eigenvalue, Bool.false_eq_true, ite_false, neg_one_smul] using hE false v₀
      · simpa only [RowSign.eigenvalue, ite_true, one_smul] using hE true v₁
    change ‖E false v₀ + E true v₁‖ = ‖v.val‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [pow_two]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hTarget,
      LinearIsometry.norm_map, LinearIsometry.norm_map, ← sum_coordinate T Q preserves v,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (coordinates_orthogonal T Q preserves v)]
    rfl

theorem assemble_apply (v : Q) :
    assemble T Q preserves E hE v =
      E false (coordinate T Q preserves false v) + E true (coordinate T Q preserves true v) := rfl

/-- The joined isometry intertwines any common additive action on the two
parity components, including the conjugate-linear mate. -/
theorem assemble_intertwines (A : H.E →+ H.E) (D : Q → Q)
    (Dpart : ∀ even, piece T Q even → piece T Q even)
    (hpart : ∀ even v, coordinate T Q preserves even (D v) =
      Dpart even (coordinate T Q preserves even v))
    (hcopy : ∀ even v, A (E even v) = E even (Dpart even v))
    (v : Q) :
    A (assemble T Q preserves E hE v) = assemble T Q preserves E hE (D v) := by
  rw [assemble_apply, map_add, hcopy, hcopy, assemble_apply, hpart, hpart]

/-- If both pieces satisfy a common linear read, so does their sum. -/
theorem assemble_read (A : Op H) (h : ∀ even v, A (E even v) = E even v) (v : Q) :
    A (assemble T Q preserves E hE v) = assemble T Q preserves E hE v := by
  rw [assemble_apply, map_add, h, h]

end QG.Scalar.Binding.BindingParityInsert
