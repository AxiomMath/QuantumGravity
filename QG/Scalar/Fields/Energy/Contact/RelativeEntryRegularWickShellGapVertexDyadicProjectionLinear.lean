import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedEvents

/-! The physical spatial operations preserve signed differences. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_rotation_integrable wickVertexDyadic_signConjugate
  wickVertexDyadic_mateConjugate from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSymmetry

private theorem wickVertexDyadic_rotationAverage_sub {H : Hilbert}
    (V : Rotation → Unitary H H) (hV : ∀ v, Continuous fun g => V g v)
    (hInv : ∀ v, Continuous fun g => (V g).symm v) (T B : Op H) :
    wickVertexDyadic_rotationAverage V hV hInv (T-B) =
      wickVertexDyadic_rotationAverage V hV hInv T - wickVertexDyadic_rotationAverage V hV hInv B := by
  ext v
  change (∫ g, wickVertexDyadic_rotationOrbit V (T-B) v g ∂rotationHaar) =
    (∫ g, wickVertexDyadic_rotationOrbit V T v g ∂rotationHaar) -
      ∫ g, wickVertexDyadic_rotationOrbit V B v g ∂rotationHaar
  rw [← integral_sub (wickVertexDyadic_rotation_integrable V hV hInv T v)
    (wickVertexDyadic_rotation_integrable V hV hInv B v)]
  apply integral_congr_ae
  exact ae_of_all _ fun g => by simp [wickVertexDyadic_rotationOrbit]

private theorem wickVertexDyadic_signConjugate_sub {H : Hilbert} (S : Sectors H) (T B : Op H) :
    wickVertexDyadic_signConjugate S (T-B) =
      wickVertexDyadic_signConjugate S T - wickVertexDyadic_signConjugate S B := by
  ext v
  change S.sign ((T-B) (S.sign v)) = S.sign (T (S.sign v)) - S.sign (B (S.sign v))
  rw [sub_apply, map_sub]

private theorem wickVertexDyadic_mateConjugate_sub {H : Hilbert} (S : Sectors H) (T B : Op H) :
    wickVertexDyadic_mateConjugate S (T-B) =
      wickVertexDyadic_mateConjugate S T - wickVertexDyadic_mateConjugate S B := by
  ext v
  change S.mateEquiv ((T-B) (S.mateEquiv v)) =
    S.mateEquiv (T (S.mateEquiv v)) - S.mateEquiv (B (S.mateEquiv v))
  rw [sub_apply, map_sub]

theorem wickVertexDyadic_physicalSymmetry_sub {H : Hilbert} (S : Sectors H) (T B : Op H) :
    wickVertexDyadic_physicalSymmetry S (T-B) =
      wickVertexDyadic_physicalSymmetry S T - wickVertexDyadic_physicalSymmetry S B := by
  let A := wickVertexDyadic_rotationAverage (wickVertexDyadic_physicalRotation S)
    (wickVertexDyadic_physicalRotation_continuous S) (wickVertexDyadic_physicalRotation_inv_continuous S)
  let P (X : Op H) := (2⁻¹ : ℂ) • (A X + wickVertexDyadic_signConjugate S (A X))
  have hA : A (T-B) = A T - A B := wickVertexDyadic_rotationAverage_sub _ _ _ T B
  have hP : P (T-B) = P T - P B := by
    unfold P
    rw [hA, wickVertexDyadic_signConjugate_sub]
    rw [show A T - A B +
        (wickVertexDyadic_signConjugate S (A T) - wickVertexDyadic_signConjugate S (A B)) =
        (A T + wickVertexDyadic_signConjugate S (A T)) -
          (A B + wickVertexDyadic_signConjugate S (A B)) by abel, smul_sub]
  change (2⁻¹ : ℂ) • (P (T-B) - wickVertexDyadic_mateConjugate S (P (T-B))) =
    (2⁻¹ : ℂ) • (P T - wickVertexDyadic_mateConjugate S (P T)) -
      (2⁻¹ : ℂ) • (P B - wickVertexDyadic_mateConjugate S (P B))
  rw [hP, wickVertexDyadic_mateConjugate_sub]
  simp only [smul_sub]
  abel

theorem wickVertexDyadic_projectedShell_sub {H : Hilbert} (S : Sectors H)
    (ħ wE wSq : ℝ) (T B : Op H) :
    wickVertexDyadic_projectedShell S ħ wE wSq (T-B) =
      wickVertexDyadic_projectedShell S ħ wE wSq T - wickVertexDyadic_projectedShell S ħ wE wSq B := by
  unfold wickVertexDyadic_projectedShell relativeEntry_countOrderedAverages
  rw [wickVertexDyadic_physicalSymmetry_sub, relativeEntry_countAverage_sub, relativeEntry_countAverage_sub]

end QG.Scalar.Fields
