import QG.Scalar.Fields.Flight.Screen.FlightFrameFactor
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalMapMode

/-! Orthogonal covariance passes to the real adjoint and the frame part. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter MeasureTheory
open QG.ScalarModel QG.Boson QG.Scalar.Geometry QG.Scalar.Fields
open QG.Scalar.Binding.PressureFillingGateCovariance (componentRotation)
open scoped InnerProductSpace

open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection
open private rotate_amplitude rotate_ae from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow
open private rotate_add rotate_inverse from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalEnergy
open private pair_rotate from QG.Scalar.Measurements.Stations.AngularModes.StationSphericalMapMode

set_option autoImplicit false

private def Rotates (U : Space3 ≃ₗᵢ[ℝ] Space3) (u v : amplitudeSpace) : Prop :=
  frameRep v.val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep u.val)

private theorem rotated_point (U : Space3 ≃ₗᵢ[ℝ] Space3) (u : amplitudeSpace) :
    ∃ v, Rotates U u v := by
  obtain ⟨f, hf, rfl⟩ := point_repr u
  refine ⟨amplitudePoint (rotate_amplitude U hf), ?_⟩
  exact (frameRep_ampLp (rotate_amplitude U hf)).trans (rotate_ae U (frameRep_ampLp hf)).symm

private theorem rotates_reverse {U : Space3 ≃ₗᵢ[ℝ] Space3} {u v : amplitudeSpace}
    (h : Rotates U u v) : Rotates U.symm v u := by
  have hInv := rotate_ae U.symm h
  rw [rotate_inverse] at hInv
  exact hInv.symm

private theorem inner_frameRep (u v : amplitudeSpace) :
    ⟪u, v⟫_ℂ = pairAmp (frameRep u.val) (frameRep v.val) := by
  obtain ⟨f, hf, rfl⟩ := point_repr u
  obtain ⟨g, hg, rfl⟩ := point_repr v
  exact (amplitudePoint_inner hf hg).trans
    (realFrame_pair_congr (frameRep_ampLp hf) (frameRep_ampLp hg)).symm

private theorem rotates_inner {U : Space3 ≃ₗᵢ[ℝ] Space3} {u v x y : amplitudeSpace}
    (hu : Rotates U u v) (hx : Rotates U x y) : ⟪v, y⟫_ℂ = ⟪u, x⟫_ℂ := by
  rw [inner_frameRep, inner_frameRep, realFrame_pair_congr hu hx, pair_rotate, rotate_inverse]

private theorem rotates_add {U : Space3 ≃ₗᵢ[ℝ] Space3} {u v x y : amplitudeSpace}
    (hu : Rotates U u v) (hx : Rotates U x y) : Rotates U (u + x) (v + y) := by
  exact (frameRep_add v.val y.val).trans
    ((hu.add hx).trans (by
      rw [← rotate_add U (frameRep u.val) (frameRep x.val)]
      exact (rotate_ae U (frameRep_add u.val x.val)).symm))

private theorem rotates_smul {U : Space3 ≃ₗᵢ[ℝ] Space3} {u v : amplitudeSpace}
    (a : ℂ) (hu : Rotates U u v) : Rotates U (a • u) (a • v) := by
  have hSmul : QG.Scalar.Laboratory.facePastRotateAmp U (a • frameRep u.val) =
      a • QG.Scalar.Laboratory.facePastRotateAmp U (frameRep u.val) := by
    funext k
    exact Matrix.mulVec_smul (componentRotation U) a (frameRep u.val (U.symm k))
  exact (frameRep_smul a v.val).trans ((hu.const_smul a).trans (by
    rw [← hSmul]
    exact (rotate_ae U (frameRep_smul a u.val)).symm))

/-- Covariance of the first operator in a flight frame factor passes to its frame part. -/
theorem pilotGrazingRotatePart {b M : ℝ}
    {q : (amplitudeSpace →L[ℝ] amplitudeSpace) × (amplitudeSpace →L[ℝ] amplitudeSpace)}
    (hq : FlightFrameFactor b M q)
    (h : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) (u v : amplitudeSpace),
      frameRep v.val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep u.val) →
      frameRep (q.1 v).val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep (q.1 u).val)) :
    ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) (u v : amplitudeSpace),
      frameRep v.val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep u.val) →
      frameRep (flightFramePart q v).val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep (flightFramePart q u).val) := by
  intro U u v huv
  have hAdj {x y : amplitudeSpace} (hxy : Rotates U x y) : Rotates U (q.2 x) (q.2 y) := by
    obtain ⟨z, hz⟩ := rotated_point U (q.2 x)
    have hTest (w : amplitudeSpace) : (⟪w, q.2 y⟫_ℂ).re = (⟪w, z⟫_ℂ).re := by
      obtain ⟨w', hw'⟩ := rotated_point U.symm w
      have hw : Rotates U w' w := by
        simpa only [LinearIsometryEquiv.symm_symm] using rotates_reverse hw'
      calc
        _ = (⟪q.1 w, y⟫_ℂ).re := (hq.1 w y).symm
        _ = (⟪q.1 w', x⟫_ℂ).re := congrArg Complex.re (rotates_inner (h U w' w hw) hxy)
        _ = (⟪w', q.2 x⟫_ℂ).re := hq.1 w' x
        _ = _ := (congrArg Complex.re (rotates_inner hw hz)).symm
    have hNorm : ‖q.2 y - z‖ ^ 2 = 0 := by
      calc
        _ = RCLike.re ⟪q.2 y - z, q.2 y - z⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
        _ = 0 := by
          change (⟪q.2 y - z, q.2 y - z⟫_ℂ).re = 0
          rw [inner_sub_right (𝕜 := ℂ), Complex.sub_re, hTest, sub_self]
    have he : q.2 y = z := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hNorm))
    rw [he]
    exact hz
  change Rotates U
    ((1 / 4 : ℝ) • ((q.1 u + q.2 u) + Complex.I • (q.1 (Complex.I • u) + q.2 (Complex.I • u))))
    ((1 / 4 : ℝ) • ((q.1 v + q.2 v) + Complex.I • (q.1 (Complex.I • v) + q.2 (Complex.I • v))))
  have hI := rotates_smul Complex.I huv
  simpa only [algebraMap_smul] using
    rotates_smul (algebraMap ℝ ℂ (1 / 4)) (rotates_add (rotates_add (h U u v huv) (hAdj huv))
      (rotates_smul Complex.I (rotates_add (h U _ _ hI) (hAdj hI))))

end QG.Scalar.Measurements.Stations
