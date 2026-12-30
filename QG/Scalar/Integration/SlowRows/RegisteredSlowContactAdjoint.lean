import QG.Scalar.Integration.SlowRows.RegisteredSlowContactRead

/-! Adjoint local readback for the three-count contact. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open private countOuterRow countMiddleTranslate
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Taking the adjoint interchanges the outer modes and uses the adjoint
of the same middle operator. -/
theorem slow_contact_adjoint {H : Hilbert} (S : Sectors H) {ħ : ℝ} (hħ : ħ ≠ 0) (T : Op H)
    (hT : ∀ n u, orderedCount S n u = u → orderedCount S (n+3) (T u) = T u)
    {N : ℕ} (C : WickVertexCubeFamily N) (a d : WickVertexCubeLabel N)
    {r R : ℕ} (hR : r+3 ≤ R) (u v : H.E) (hv : v ∈ orderedLow S r) :
    star (∑' m, ∫ b, ⟪countOuterRow S (m+3) (C.amplitude a) v b,
      countMiddleTranslate S ħ T b (countOuterRow S m (C.amplitude d) u b)⟫_ℂ) =
      ∫ b, ⟪fieldRemove S R (C.amplitude d) (fieldLocalInput S ħ b u),
        T.adjoint (fieldRemove S R (C.amplitude a) (fieldLocalInput S ħ b v))⟫_ℂ := by
  rw [slow_contact_read S hħ T hT C a d hR v u (Or.inl hv)]
  simp only [Complex.star_def, ← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun b => by
    let x := fieldRemove S R (C.amplitude a) (fieldLocalInput S ħ b v)
    let y := fieldRemove S R (C.amplitude d) (fieldLocalInput S ħ b u)
    change conj ⟪x, T y⟫_ℂ = ⟪y, T.adjoint x⟫_ℂ
    exact (inner_conj_symm (T y) x).trans (T.adjoint_inner_right y x).symm

end QG.Scalar.Integration.RegisteredSplitting
