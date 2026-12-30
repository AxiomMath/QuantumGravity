import QG.Scalar.Integration.Splitting.RegisteredSplittingHaarMotion
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicPhysicalHaar

/-! Spatial commutation and parity of the signed shell after its physical Haar projection. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson QG.Spectral QG.Scalar.Fields
open QG.Scalar.Binding (vacancyLorentzRotation)
open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_restFrame from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction
open private wickVertexDyadic_rotation_integrable wickVertexDyadic_signConjugate
  wickVertexDyadic_mateConjugate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSymmetry

set_option autoImplicit false
set_option maxHeartbeats 950000

variable {H : Hilbert} (S : Sectors H)

private theorem adjoint_commutes_unitary (V : Unitary H H) (U : Op H)
    (h : ∀ v, U (V v) = V (U v)) (v : H.E) : U.adjoint (V v) = V (U.adjoint v) := by
  apply ext_inner_left ℂ
  intro w
  obtain ⟨z, rfl⟩ := V.surjective w
  rw [ContinuousLinearMap.adjoint_inner_right, V.inner_map_map, h, V.inner_map_map,
    ContinuousLinearMap.adjoint_inner_right]

private theorem average_spatial {h : ℝ} (hh : h ≠ 0) (U : Op H)
    (hU : ∀ y v, U (spatialTranslation S h y v) = spatialTranslation S h y (U v))
    (y : Space3) (v : H.E) :
    let A := wickVertexDyadic_rotationAverage (wickVertexDyadic_physicalRotation S)
      (wickVertexDyadic_physicalRotation_continuous S)
      (wickVertexDyadic_physicalRotation_inv_continuous S) U
    A (spatialTranslation S h y v) = spatialTranslation S h y (A v) := by
  intro A
  let V := wickVertexDyadic_physicalRotation S
  let R (g : Rotation) := (vacancyLorentzRotation (wickVertexDyadic_restFrame g)
    (wickVertexDyadic_restFrame_fixes_time g 1)).val
  let T := spatialTranslation S h
  have forward (g : Rotation) (z : Space3) (u : H.E) : V g (T z u) = T (R g z) (V g u) :=
    rotation_spatial S hh (wickVertexDyadic_restFrame g) (wickVertexDyadic_restFrame_fixes_time g 1) z u
  have inverse (g : Rotation) (u : H.E) :
      (V g).symm (T y u) = T ((R g).symm y) ((V g).symm u) := by
    apply (V g).injective
    rw [(V g).apply_symm_apply, forward, (R g).apply_symm_apply, (V g).apply_symm_apply]
  have orbit (g : Rotation) :
      wickVertexDyadic_rotationOrbit V U (T y v) g =
        T y (wickVertexDyadic_rotationOrbit V U v g) := by
    unfold wickVertexDyadic_rotationOrbit
    rw [inverse, hU, forward, (R g).apply_symm_apply]
  let P := (unitaryOp (T y)).restrictScalars ℝ
  change (∫ g, wickVertexDyadic_rotationOrbit V U (T y v) g ∂rotationHaar) =
    P (∫ g, wickVertexDyadic_rotationOrbit V U v g ∂rotationHaar)
  rw [← P.integral_comp_comm (wickVertexDyadic_rotation_integrable V
    (wickVertexDyadic_physicalRotation_continuous S)
    (wickVertexDyadic_physicalRotation_inv_continuous S) U v)]
  exact integral_congr_ae (ae_of_all _ orbit)

/-- The canonical spatial Haar average and parity projections preserve
spatial translations and commute with every proper rest-frame rotation. -/
theorem physical_motion (c : Constants) (U : Op H)
    (hU : ∀ (y : Space3) (v : H.E),
      let T := (S.fock c.hbar).charge.bounded (character c.hbar (0, y))
      U (T v) = T (U v)) :
    let M := wickVertexDyadic_physicalSymmetry S (U + U.adjoint)
    (∀ v, M (S.sign v) = S.sign (M v)) ∧
      (∀ v, M (S.mate v) = -S.mate (M v)) ∧
      (∀ (y : Space3) (v : H.E),
        let T := (S.fock c.hbar).charge.bounded (character c.hbar (0, y))
        M (T v) = T (M v)) ∧
      (∀ A : Lorentz, A.L (1, 0) = (1, 0) → ∀ v, M (S.boost A v) = S.boost A (M v)) := by
  intro M
  let V := wickVertexDyadic_physicalRotation S
  let A := wickVertexDyadic_rotationAverage V (wickVertexDyadic_physicalRotation_continuous S)
    (wickVertexDyadic_physicalRotation_inv_continuous S) (U + U.adjoint)
  let B₀ := (2⁻¹ : ℂ) • (A + wickVertexDyadic_signConjugate S A)
  have parity (v : H.E) : S.sign (M v) = M (S.sign v) ∧ S.mate (M v) = -M (S.mate v) :=
    wickVertexDyadic_symmetryProjection_parity S V (wickVertexDyadic_physicalRotation_continuous S)
      (wickVertexDyadic_physicalRotation_inv_continuous S) (U + U.adjoint) v
  have preserve (P : Op H) (hA : ∀ v, A (P v) = P (A v))
      (hs : ∀ v, S.sign (P v) = P (S.sign v))
      (hm : ∀ v, S.mate (P v) = P (S.mate v)) (v : H.E) : M (P v) = P (M v) := by
    have hB (u : H.E) : B₀ (P u) = P (B₀ u) := by
      change (2⁻¹ : ℂ) • (A (P u) + S.sign (A (S.sign (P u)))) =
        P ((2⁻¹ : ℂ) • (A u + S.sign (A (S.sign u))))
      rw [map_smul, map_add, hA, hs, hA, hs]
    change (2⁻¹ : ℂ) • (B₀ (P v) - S.mate (B₀ (S.mate (P v)))) =
      P ((2⁻¹ : ℂ) • (B₀ v - S.mate (B₀ (S.mate v))))
    rw [map_smul, map_sub, hB, hm, hB, hm]
  have raw (y : Space3) (v : H.E) :
      (U + U.adjoint) (spatialTranslation S c.hbar y v) =
        spatialTranslation S c.hbar y ((U + U.adjoint) v) := by
    simp only [add_apply, map_add]
    exact congrArg₂ (· + ·) (hU y v)
      (adjoint_commutes_unitary (spatialTranslation S c.hbar y) U (hU y) v)
  refine ⟨fun v => (parity v).1.symm, ?_, ?_, ?_⟩
  · intro v
    simpa only [neg_neg] using congrArg Neg.neg (parity v).2.symm
  · intro y v
    exact preserve (unitaryOp (spatialTranslation S c.hbar y))
      (average_spatial S c.quantum.ne' (U + U.adjoint) raw y) (sign_spatial S c.hbar y)
      (mate_spatial S c.quantum.ne' y) v
  · intro A₀ hA₀ v
    obtain ⟨g, rfl⟩ := rest_frame A₀ hA₀
    have hg := wickVertexDyadic_restFrame_fixes_time g 1
    exact preserve (unitaryOp (S.boost (wickVertexDyadic_restFrame g)))
      (fun u => (wickVertexDyadic_physicalHaar_commutes S (U + U.adjoint) g u).symm)
      (fun u => (rotation_sign S c.hbar _ hg u).symm)
      (fun u => (rotation_mate S c.hbar _ hg u).symm) v

end QG.Scalar.Integration.RegisteredSplitting
