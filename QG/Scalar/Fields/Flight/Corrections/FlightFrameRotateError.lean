import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateGradient
import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateRestore
import QG.Scalar.Geometry.Flow.CutLimit

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 250000

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Out" => amplitudeSpace →L[ℂ] (Component → FourierLp)
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open private rotate_sub rotate_normAmp from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow
open private normAmp_add_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

theorem flight_frame_rotate_error {c : Constants} {C : Chart c} {B : StationaryEnergy c}
    (e : Canonical.Evolution C) (G : PhaseGradient B) (hg : e.grad = G.grad)
    {y : Amp} (hy : inBall e.radius y) (hG : inBall G.radius y)
    (R : Rot) (hRad : QG.Scalar.Laboratory.facePastRotateAmp R y =ᵐ[volume] y)
    {P : FrameOp} (hP : ∀ u, frameRep (P u).val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp R (frameRep u.val))
    {U : Out}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    {l : ℝ} (hl : 2 ≤ l) (u v w : amplitudeSpace)
    (hBand : ∀ i, flightFrameBandCut l (U (w-P v) i) = U (w-P v) i) :
    let D := fun a b => normAmp (flightFrameRestore c l b -
      vectorField (G.linearization y (flightFrameRestore c l a)))
    ‖w-P v‖ ≤ (Real.sqrt c.hbar)⁻¹ * (D (P u) w + D u v) := by
  intro D
  let F := flightFrameRestore c l
  let A (a : amplitudeSpace) := vectorField (G.linearization y (F a))
  let d₁ := F w - A (P u)
  let d₂ := F (P v) - A (P u)
  have hSmooth := (flight_frame_restore c ((by norm_num : (1 : ℝ) ≤ 2).trans hl)).1
  have hRestore (a : amplitudeSpace) : F (P a) =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp R (F a) :=
    flight_frame_rotate_restore c l R (hP a)
  have hVelocity : A (P u) =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp R (A u) :=
    flight_frame_rotate_gradient e G hg hy hG R hRad
      (hSmooth u 2) (hSmooth (P u) 2) (hRestore u)
  have hResidual : d₂ =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp R (F v - A u) := by
    rw [rotate_sub]
    exact (hRestore v).sub hVelocity
  have hResidualNorm : normAmp d₂ = D u v :=
    (Geometry.DifferenceProof.normCongr hResidual).trans (rotate_normAmp R (F v - A u))
  have hAmp (a : amplitudeSpace) : Amplitude (F a) :=
    (amplitude_norm_of_X (hSmooth a 2)).1
  have hVelocityAmp : Amplitude (A (P u)) :=
    (vectorField_amplitude_bound (G.linearization_X y (F (P u)))).1
  have hd₂ : Amplitude d₂ := amplitude_sub (hAmp (P v)) hVelocityAmp
  have hNeg : normAmp (-d₂) = normAmp d₂ := by
    rw [← ampLp_norm (amplitude_neg hd₂), ampLp_neg hd₂, norm_neg, ampLp_norm hd₂]
  have hSplit : F w - F (P v) = d₁ + -d₂ := by
    dsimp only [d₁, d₂]
    abel
  have hTriangle : normAmp (F w - F (P v)) ≤ D (P u) w + D u v := by
    calc
      _ = normAmp (d₁ + -d₂) := congrArg normAmp hSplit
      _ ≤ normAmp d₁ + normAmp (-d₂) :=
        normAmp_add_le (amplitude_sub (hAmp w) hVelocityAmp) (amplitude_neg hd₂)
      _ = D (P u) w + D u v := congrArg (normAmp d₁ + ·) (hNeg.trans hResidualNorm)
  exact (flight_frame_unrestore c hU hl hBand).trans
    (mul_le_mul_of_nonneg_left hTriangle (inv_nonneg.mpr (Real.sqrt_nonneg _)))

end QG.Scalar.Fields
