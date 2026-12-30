import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthSpace
import QG.Scalar.Fields.Flight.Screen.FlightFramePhysical

/-! The inverse frame preserves rotation covariance of its leading and correction generators. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel Boson QG.Scalar.Geometry Fields Filter MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

attribute [local instance] flightFrameTopology

open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection
open private rotate_amplitude rotate_normAmp rotate_ae from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow

local notation "FrameOp" => (amplitudeSpace →L[ℝ] amplitudeSpace)

private theorem frameExponential_rotationExists (U : Space3 ≃ₗᵢ[ℝ] Space3) (u : amplitudeSpace) :
    ∃ v : amplitudeSpace, (frameRep v.val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep u.val)) ∧
      ‖v‖ = ‖u‖ := by
  obtain ⟨f, hf, rfl⟩ := point_repr u
  let hg := rotate_amplitude U hf
  refine ⟨amplitudePoint hg, (frameRep_ampLp hg).trans
    (rotate_ae U (frameRep_ampLp hf).symm), ?_⟩
  exact (ampLp_norm hg).trans ((rotate_normAmp U f).trans (ampLp_norm hf).symm)

private theorem frameExponential_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3) :
    ∃ R : FrameOp, ∀ u : amplitudeSpace,
      frameRep (R u).val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep u.val) := by
  let r (u : amplitudeSpace) := (frameExponential_rotationExists U u).choose
  have hr (u : amplitudeSpace) :
      frameRep (r u).val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep u.val) :=
    (frameExponential_rotationExists U u).choose_spec.1
  have hAdd (f g : Amp) : QG.Scalar.Laboratory.facePastRotateAmp U (f + g) =
      QG.Scalar.Laboratory.facePastRotateAmp U f + QG.Scalar.Laboratory.facePastRotateAmp U g :=
    funext fun _ => Matrix.mulVec_add _ _ _
  have hSmul (a : ℂ) (f : Amp) : QG.Scalar.Laboratory.facePastRotateAmp U (a • f) = a • QG.Scalar.Laboratory.facePastRotateAmp U f := by
    funext k
    simp only [QG.Scalar.Laboratory.facePastRotateAmp, Pi.smul_apply, Matrix.mulVec_smul]
  let R₀ : amplitudeSpace →ₗ[ℂ] amplitudeSpace :=
    { toFun := r
      map_add' := fun u v => by
        apply Subtype.ext
        apply frameRep_ext
        refine (hr (u + v)).trans ((rotate_ae U (frameRep_add u.val v.val)).trans ?_)
        rw [hAdd]
        exact ((hr u).symm.add (hr v).symm).trans (frameRep_add (r u).val (r v).val).symm
      map_smul' := fun a u => by
        change r (a • u) = a • r u
        apply Subtype.ext
        apply frameRep_ext
        refine (hr (a • u)).trans ((rotate_ae U (frameRep_smul a u.val)).trans ?_)
        rw [hSmul]
        exact ((hr u).symm.const_smul a).trans (frameRep_smul a (r u).val).symm }
  let R : FrameOp := (R₀.mkContinuous 1 fun u => by
    rw [one_mul]
    exact (frameExponential_rotationExists U u).choose_spec.2.le).restrictScalars ℝ
  exact ⟨R, hr⟩

theorem pilotGrazingFrameExponential {A : amplitudeSpace →L[ℝ] amplitudeSpace}
    {p : List ((amplitudeSpace →L[ℝ] amplitudeSpace) × (amplitudeSpace →L[ℝ] amplitudeSpace))}
    {T : Tangent}
    (hA : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) (u v : amplitudeSpace),
      frameRep v.val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep u.val) →
      frameRep (A v).val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep (A u).val))
    (hp : ∀ q ∈ p, ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) (u v : amplitudeSpace),
      frameRep v.val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep u.val) →
      frameRep (flightFramePart q v).val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep (flightFramePart q u).val))
    (hT : ∀ {f : Amp} (hf : Amplitude f), ∃ h : Amplitude (T.inverse f), amplitudePoint h =
      NormedSpace.exp (-A) (p.foldl (fun u q => NormedSpace.exp (-flightFramePart q) u)
        (amplitudePoint hf))) :
    StationRotationMap T.inverse := by
  refine ⟨T.continuous.2, ?_⟩
  intro U f hf
  obtain ⟨R, hR⟩ := frameExponential_rotation U
  have hCommute (B : FrameOp) (hB : ∀ u v : amplitudeSpace,
      frameRep v.val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep u.val) →
      frameRep (B v).val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep (B u).val)) : Commute B R := by
    change B * R = R * B
    apply ContinuousLinearMap.ext
    intro u
    apply Subtype.ext
    exact frameRep_ext ((hB u (R u) (hR u)).trans (hR (B u)).symm)
  have hExp (B : FrameOp) (hB : Commute B R) (u : amplitudeSpace) :
      NormedSpace.exp (-B) (R u) = R (NormedSpace.exp (-B) u) := by
    let : Ring FrameOp := ContinuousLinearMap.ring
    exact congrArg (fun C : FrameOp => C u) hB.neg_left.exp_left.eq
  let step (u : amplitudeSpace) (q : FrameOp × FrameOp) :=
    NormedSpace.exp (-flightFramePart q) u
  have hFold (qs : List (FrameOp × FrameOp))
      (hqs : ∀ q ∈ qs, Commute (flightFramePart q) R) (u : amplitudeSpace) :
      qs.foldl step (R u) = R (qs.foldl step u) := by
    induction qs generalizing u with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.foldl_cons]
      rw [show step (R u) q = R (step u q) from hExp _ (hqs q (by simp)) u]
      exact ih (fun b hb => hqs b (List.mem_cons_of_mem _ hb)) (step u q)
  let hg := rotate_amplitude U hf
  have hPoint : amplitudePoint hg = R (amplitudePoint hf) := by
    apply Subtype.ext
    apply frameRep_ext
    exact (frameRep_ampLp hg).trans
      ((rotate_ae U (frameRep_ampLp hf).symm).trans (hR (amplitudePoint hf)).symm)
  obtain ⟨hInv, hInvEq⟩ := hT hf
  obtain ⟨hInvRot, hInvRotEq⟩ := hT hg
  have hOutput : amplitudePoint hInvRot = R (amplitudePoint hInv) := by
    rw [hInvRotEq, hInvEq, hPoint]
    change NormedSpace.exp (-A) (p.foldl step (R (amplitudePoint hf))) =
      R (NormedSpace.exp (-A) (p.foldl step (amplitudePoint hf)))
    rw [hFold p (fun q hq => hCommute _ (hp q hq U))]
    exact hExp A (hCommute A (hA U)) _
  have hOutputRep : frameRep (amplitudePoint hInvRot).val =ᵐ[volume]
      QG.Scalar.Laboratory.facePastRotateAmp U (frameRep (amplitudePoint hInv).val) := by
    rw [hOutput]
    exact hR _
  exact (frameRep_ampLp hInvRot).symm.trans
    (hOutputRep.trans (rotate_ae U (frameRep_ampLp hInv)))

end QG.Scalar.Measurements.Stations
