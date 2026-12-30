import QG.Scalar.Scattering.DatedPackets.FieldWindowFlight

/-! Free-flight commutation through the physical symmetry projection. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open private rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_rotation_integrable wickVertexDyadic_signConjugate
  wickVertexDyadic_mateConjugate from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSymmetry

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Commutation with every free flight is preserved by Haar, sign and
mate symmetrization on the same Fock carrier. -/
theorem slow_symmetry_flight {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (T : Op x.H)
    (hT : ∀ t v, T (fieldFlight x t v) = fieldFlight x t (T v)) :
    ∀ t v, wickVertexDyadic_physicalSymmetry S T (fieldFlight x t v) =
      fieldFlight x t (wickVertexDyadic_physicalSymmetry S T v) := by
  let V := wickVertexDyadic_physicalRotation S
  let A := wickVertexDyadic_rotationAverage V (wickVertexDyadic_physicalRotation_continuous S)
    (wickVertexDyadic_physicalRotation_inv_continuous S) T
  let B := (2⁻¹ : ℂ) • (A + wickVertexDyadic_signConjugate S A)
  have hA (t : ℝ) (v : x.H.E) : A (fieldFlight x t v) = fieldFlight x t (A v) := by
    change (∫ g, wickVertexDyadic_rotationOrbit V T (fieldFlight x t v) g ∂rotationHaar) =
      fieldFlight x t (∫ g, wickVertexDyadic_rotationOrbit V T v g ∂rotationHaar)
    have hIntegral : fieldFlight x t (∫ g, wickVertexDyadic_rotationOrbit V T v g ∂rotationHaar) =
        ∫ g, fieldFlight x t (wickVertexDyadic_rotationOrbit V T v g) ∂rotationHaar :=
      (((fieldFlight x t).restrictScalars ℝ).integral_comp_comm
        (wickVertexDyadic_rotation_integrable V (wickVertexDyadic_physicalRotation_continuous S)
          (wickVertexDyadic_physicalRotation_inv_continuous S) T v)).symm
    rw [hIntegral]
    apply integral_congr_ae
    exact ae_of_all _ fun g => by
      change V g (T ((V g).symm (fieldFlight x t v))) =
        fieldFlight x t (V g (T ((V g).symm v)))
      simp only [V, wickVertexDyadic_physicalRotation_symm,
        ← fieldWindowFlight_rotation S hF, hT]
  have hSign (t : ℝ) (v : x.H.E) :
      wickVertexDyadic_signConjugate S A (fieldFlight x t v) =
        fieldFlight x t (wickVertexDyadic_signConjugate S A v) := by
    change S.sign (A (S.sign (fieldFlight x t v))) = fieldFlight x t (S.sign (A (S.sign v)))
    rw [← fieldWindowFlight_sign S hF, hA, ← fieldWindowFlight_sign S hF]
  have hB (t : ℝ) (v : x.H.E) : B (fieldFlight x t v) = fieldFlight x t (B v) := by
    simp only [B, smul_apply, add_apply, map_smul, map_add, hA, hSign]
  have hMate (t : ℝ) (v : x.H.E) :
      wickVertexDyadic_mateConjugate S B (fieldFlight x t v) =
        fieldFlight x t (wickVertexDyadic_mateConjugate S B v) := by
    change S.mate (B (S.mate (fieldFlight x t v))) = fieldFlight x t (S.mate (B (S.mate v)))
    have hRev : S.mate (fieldFlight x t v) = fieldFlight x (-t) (S.mate v) := by
      rw [fieldWindowFlight_mate S hF, neg_neg]
    rw [hRev, hB, ← fieldWindowFlight_mate S hF]
  intro t v
  change ((2⁻¹ : ℂ) • (B - wickVertexDyadic_mateConjugate S B)) (fieldFlight x t v) =
    fieldFlight x t (((2⁻¹ : ℂ) • (B - wickVertexDyadic_mateConjugate S B)) v)
  simp only [smul_apply, sub_apply, map_smul, map_sub, hB, hMate]

end QG.Scalar.Integration.RegisteredSplitting
