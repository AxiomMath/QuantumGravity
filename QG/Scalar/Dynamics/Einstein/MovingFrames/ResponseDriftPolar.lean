import QG.Scalar.Dynamics.Einstein.Fluctuations.KickSelf
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadDriftLipschitz
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! The amplitude polarization of the exact kick drift. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private drift_eq driftInput from QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadDriftLipschitz

set_option autoImplicit false

variable {c : Constants} (A : Shear c) {l : ℝ} (hl : 0 < l)

/-- The kick drift depends only on the amplitude class of its input. -/
theorem response_drift_congr {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (he : f =ᵐ[volume] g) :
    responseLargeKickCenterLabel A hl f - f = responseLargeKickCenterLabel A hl g - g := by
  have hScaled : (l • f : Amp) =ᵐ[volume] l • g := he.const_smul (l : ℂ)
  have hShift : driftInput l f = driftInput l g :=
    shift_congr (dilate_valid hl (line_valid hf l)) (dilate_valid hl (line_valid hg l))
      (dilate_congr_amp hl hScaled)
  rw [drift_eq, drift_eq, hShift]

private theorem response_drift_polar_tangent {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    QuadraticMap.polar (fun u => responseLargeKickCenterLabel A hl u - u) f g =ᵐ[volume]
      (kickTangent A hl f).direct g - g := by
  let C := responseLargeKickCenterLabel A hl
  let T := (kickTangent A hl f).direct
  have hRay : C (f + (1 : ℝ) • g) =ᵐ[volume] C f + (1 : ℝ) • T g + (1 : ℝ)^2 • (C g - g) := by
    dsimp only [T]
    rw [(kickTangent_apply A hl f hg).1]
    exact large_kick_centre_ray A hl hf hg 1
  simp only [one_smul, one_pow] at hRay
  filter_upwards [hRay] with k hk
  change C (f + g) k = C f k + T g k + (C g k - g k) at hk
  change C (f + g) k - (f k + g k) - (C f k - f k) - (C g k - g k) = T g k - g k
  rw [hk]
  abel

/-- In its second input the drift polarization acts real linearly on valid amplitudes. -/
theorem response_drift_polar_ray {f g v : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hv : Amplitude v) (t : ℝ) :
    let P := QuadraticMap.polar (fun u => responseLargeKickCenterLabel A hl u - u)
    P f (t • v + g) =ᵐ[volume] t • P f v + P f g := by
  intro P
  let T := (kickTangent A hl f).direct
  obtain ⟨_, hT⟩ := (kickTangent A hl f).continuous.1
  refine (response_drift_polar_tangent A hl hf (amplitude_add (line_valid hv t) hg)).trans ?_
  refine (((hT v hv).2.2 g hg t).sub EventuallyEq.rfl).trans ?_
  have he : t • T v + T g - (t • v + g) = t • (T v - v) + (T g - g) := by
    rw [smul_sub]
    abel
  rw [he]
  exact ((response_drift_polar_tangent A hl hf hv).symm.const_smul (t : ℂ)).add
    (response_drift_polar_tangent A hl hf hg).symm

/-- The unhalved polarization has twice the drift on the diagonal. -/
theorem response_drift_polar_diagonal {f : Amp} (hf : Amplitude f) :
    QuadraticMap.polar (fun u => responseLargeKickCenterLabel A hl u - u) f f =ᵐ[volume]
      (2 : ℝ) • (responseLargeKickCenterLabel A hl f - f) :=
  (response_drift_polar_tangent A hl hf hf).trans (kick_centre_self A hl hf).1

end QG.Scalar.Dynamics.Einstein
