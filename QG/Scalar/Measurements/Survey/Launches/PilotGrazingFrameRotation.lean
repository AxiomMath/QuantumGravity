import QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameRadial
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingRotateConvolution
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingRotateScreen

/-! The geometric logarithm acts equivariantly on the actual amplitude space. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory Filter ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Geometry
open QG.Scalar.Binding.PressureFillingGateCovariance
open private rotateConvolution_congr from QG.Scalar.Measurements.Survey.Launches.PilotGrazingRotateConvolution
open scoped ComplexConjugate

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    {B : SeedBox e hχ b τ center} {θ : Param} {D : ℝ}

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

theorem pilotGrazingFrameRotation {A : FrameOp} (hA : FlightFrameSlice B θ D A)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (u v : amplitudeSpace)
    (hv : frameRep v.val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep u.val)) :
    frameRep (A v).val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep (A u).val) := by
  let lam := fun z => 1 + (e.lift (energyData c (B.z θ))).1.1 z
  obtain ⟨_,_,hLam,d,hd,hD,_,hK,_⟩ := hA
  have hRad (z : Space3) (hz : z ≠ 0) : lam (U z) = lam z := by
    have hUz : U z ≠ 0 := fun h => hz (U.injective (h.trans (map_zero U).symm))
    exact (hLam (U z) hUz).trans (by rw [U.norm_map]; exact (hLam z hz).symm)
  have hu : Amplitude (frameRep u.val) :=
    ⟨fun j => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) j).comp_memLp u.val,u.property⟩
  let K := fun (f : Amp) k a =>
    radialAngularProductSpectrum (d a) (fun p => conj (f (-p) a)) k
  have hCov : K (frameRep v.val) =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (K (frameRep u.val)) := by
    rw [show K (frameRep v.val) = K (QG.Scalar.Laboratory.facePastRotateAmp U (frameRep u.val)) from
      rotateConvolution_congr d hv]
    exact pilotGrazingRotateConvolution U d hd (pilotGrazingFrameRadial U hRad hd hD) hu
  filter_upwards [hK v,hCov,U.symm.measurePreserving.quasiMeasurePreserving.ae (hK u),
    U.symm.measurePreserving.quasiMeasurePreserving.ae
      (Measure.ae_ne (volume : Measure Space3) (0 : Space3))] with k h₁ h₂ h₃ hk
  change frameRep (A v).val k = radialMeshFibreProjection k (K (frameRep v.val) k) at h₁
  change frameRep (A u).val (U.symm k) =
    radialMeshFibreProjection (U.symm k) (K (frameRep u.val) (U.symm k)) at h₃
  rw [h₁, h₂]
  simp only [QG.Scalar.Laboratory.facePastRotateAmp, h₃]
  simpa only [U.apply_symm_apply] using
    pilotGrazingRotateScreen U hk (K (frameRep u.val) (U.symm k))

end QG.Scalar.Measurements.Stations
