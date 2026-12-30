import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseDriftPolar
import QG.Scalar.Dynamics.Einstein.Fluctuations.KickBound

/-! Scale-uniform dependence of the kick differential on the centre. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry.Dirichlet (x_sub)
open QG.Scalar.Geometry.DifferenceProof (normCongr)
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private response_drift_polar_tangent from QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseDriftPolar

set_option autoImplicit false
set_option maxHeartbeats 900000

/-- The difference of the two direct kick tangents is bounded by the
order-two distance of their energy-coordinate centres. -/
theorem kick_tangent_difference {c : Constants} (A : Shear c) :
    ∃ D ≥ (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l) {y z : Amp}, X 2 y → X 2 z →
      Amplitude (toAmp c y) → Amplitude (toAmp c z) → ∀ {v : Amp}, Amplitude v →
        normAmp ((kickTangent A hl (toAmp c y)).direct v -
          (kickTangent A hl (toAmp c z)).direct v) ≤ D * xNorm 2 (y - z) * normAmp v := by
  obtain ⟨D,hD,hBound⟩ := kick_tangent_bound A
  refine ⟨D,hD,?_⟩
  intro l hl y z hy hz hyAmp hzAmp v hv
  let F := fun g : Amp => responseLargeKickCenterLabel A hl g - g
  let P := QuadraticMap.polar F
  have hComm (a b : Amp) : P a b = P b a := QuadraticMap.polar_comm F a b
  have hSubAmp : Amplitude (toAmp c (y - z)) := by
    rw [toAmp_sub_eq]
    exact amplitude_sub hyAmp hzAmp
  have hPolar : P (toAmp c (y - z)) v =ᵐ[volume] P (toAmp c y) v - P (toAmp c z) v := by
    rw [toAmp_sub_eq, hComm (toAmp c y - toAmp c z) v]
    have hRay := response_drift_polar_ray A hl hv hyAmp hzAmp (-1)
    change P v ((-1 : ℝ) • toAmp c z + toAmp c y) =ᵐ[volume]
      (-1 : ℝ) • P v (toAmp c z) + P v (toAmp c y) at hRay
    simpa only [neg_one_smul, neg_add_eq_sub, hComm v (toAmp c y), hComm v (toAmp c z)] using hRay
  let d (a : Amp) := (kickTangent A hl a).direct v - v
  have hPoint {a : Amp} (ha : Amplitude a) : P a v =ᵐ[volume] d a :=
    response_drift_polar_tangent A hl ha hv
  have hDiff := (hPoint hSubAmp).symm.trans (hPolar.trans ((hPoint hyAmp).sub (hPoint hzAmp)))
  have hCancel : d (toAmp c y) - d (toAmp c z) =
      (kickTangent A hl (toAmp c y)).direct v - (kickTangent A hl (toAmp c z)).direct v := by
    dsimp only [d]
    abel
  rw [hCancel] at hDiff
  rw [← normCongr hDiff]
  exact (hBound hl (x_sub hy hz) hSubAmp).2 v hv

end QG.Scalar.Dynamics.Einstein
