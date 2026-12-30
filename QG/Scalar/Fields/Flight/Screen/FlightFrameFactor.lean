import QG.Scalar.Fields.Flight.Screen.FlightFrameExponential
import QG.Scalar.Fields.Flight.Screen.FlightFramePower
import QG.Scalar.Fields.Flight.Corrections.FlightFrameCorrection
import QG.Scalar.Geometry.Flow.Composition
import QG.Scalar.Measurements.Stations.Waves.StationWaveGraphAxes

/-! One exponential in the geometric normalization, including the adjoint
and antilinear projections and the eight weights of the incident axes. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

attribute [local instance] flightFrameTopology

def flightFramePart (p : (FrameOp) × (FrameOp)) : FrameOp :=
  let J := ContinuousLinearMap.lsmul ℝ ℂ (E := amplitudeSpace) Complex.I
  let S := p.1 + p.2
  (1/4 : ℝ) • (S + J.comp (S.comp J))

/-- Before symmetrization the two entries are the real operator and
its real adjoint in the physical pairing. -/
def FlightFrameFactor (b M : ℝ) (p : (FrameOp) × (FrameOp)) : Prop :=
  (∀ u v, (⟪p.1 u,v⟫_ℂ).re = (⟪u,p.2 v⟫_ℂ).re) ∧
  ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M ∧
  ∀ j : ℕ, 0 < j → j ≤ 8 → ∀ A ∈ ({p.1,p.2} : Set (FrameOp)),
    let w := fun k : Space3 => (1+b*‖k‖)^j
    ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      amplitudePoint hg = A (amplitudePoint hf) → Amplitude (weightedAmp f w) →
      Amplitude (weightedAmp g w) ∧ normAmp (weightedAmp g w) ≤ M * normAmp (weightedAmp f w)

theorem flight_frame_factor {b M : ℝ} {p : (FrameOp) × (FrameOp)}
    (h : FlightFrameFactor b M p) :
    ∃ T : Tangent, StationWaveFrame b (Real.exp M) T ∧
      StationWaveFrame b (Real.exp M) (tangentInv T) ∧
      ∀ {f : Amp} (hf : Amplitude f),
        (∃ h : Amplitude (T.direct f),
          amplitudePoint h = (NormedSpace.exp (flightFramePart p)) (amplitudePoint hf)) ∧
        (∃ h : Amplitude (T.inverse f),
          amplitudePoint h = (NormedSpace.exp (-flightFramePart p)) (amplitudePoint hf)) := by
  obtain ⟨had,hu,hv,hw⟩ := h
  obtain ⟨B,he,hB,_,hn,hGraph⟩ := flight_frame_correction p.1 p.2 had hu hv
  have hM := (norm_nonneg B).trans hn
  have heq : flightFramePart p = B := ContinuousLinearMap.ext fun u => (he u).symm
  rw [heq]
  obtain ⟨T,hT⟩ := flight_frame_exponential B hB
  refine ⟨T,⟨?_,?_⟩,⟨?_,?_⟩,fun hf => ⟨(hT hf).1,(hT hf).2.1⟩⟩
  · intro f hf
    exact (hT hf).2.2.1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hn)
      (Real.sqrt_nonneg _))
  · intro j hj hj' f hf w hfw
    obtain ⟨hg,hg'⟩ := (hT hf).2.1
    refine flight_frame_power (-B) w hM ?_ hf hg hg' hfw
    intro u v hu hv huv huw
    have hn' : amplitudePoint (amplitude_neg hv) = B (amplitudePoint hu) := by
      have e : amplitudePoint (amplitude_neg hv) = -amplitudePoint hv :=
        Subtype.ext (ampLp_neg hv)
      rw [e,huv,neg_apply,neg_neg]
    have hWeight := hGraph w (hw j hj hj' p.1 (by simp)) (hw j hj hj' p.2 (by simp))
      hu (amplitude_neg hv) hn' huw
    have hwv : weightedAmp v w = -weightedAmp (-v) w := by
      funext k
      simp only [weightedAmp,Pi.neg_apply,smul_neg,neg_neg]
    rw [hwv]
    refine ⟨amplitude_neg hWeight.1,?_⟩
    rw [← ampLp_norm (amplitude_neg hWeight.1),ampLp_neg hWeight.1,norm_neg,
      ampLp_norm hWeight.1]
    exact hWeight.2
  · intro f hf
    exact (hT hf).2.2.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hn)
      (Real.sqrt_nonneg _))
  intro j hj hj' f hf w hfw
  obtain ⟨hg,hg'⟩ := (hT hf).1
  exact flight_frame_power B w hM
    (hGraph w (hw j hj hj' p.1 (by simp)) (hw j hj hj' p.2 (by simp))) hf hg hg' hfw

end QG.Scalar.Fields
