import QG.Scalar.Fields.Flight.Screen.FlightFrameFactor
import QG.Scalar.Fields.Flight.Screen.FlightFrameGain
import QG.Scalar.Fields.Flight.Screen.FlightFrameIterate

/-! The inverse-order factors in `sp:III:frame-antiadjust`. The smallness of each factor is
evaluated only on the original launch. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry
open private frame_average_bound frame_point_smul from QG.Scalar.Fields.Flight.Corrections.FlightFrameCorrection
open private weighted_amp_of_bound from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

attribute [local instance] flightFrameTopology

/-- An order at most minus one correction and its real adjoint. Only
the first gained weight is needed for freezing the input. -/
def FlightFrameShift (b M : ℝ) (q : Factor) : Prop :=
  FlightFrameFactor b M q ∧
    ∀ A ∈ ({q.1,q.2} : Set (FrameOp)), ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      amplitudePoint hg = A (amplitudePoint hf) →
      let w := fun k : Space3 => 1+b*‖k‖
      Amplitude (weightedAmp g w) ∧ normAmp (weightedAmp g w) ≤ M * normAmp f

private theorem frame_shift_norm {b M : ℝ} {q : Factor} (h : FlightFrameShift b M q) :
    ‖flightFramePart q‖ ≤ M := by
  obtain ⟨had,hu,hv,_⟩ := h.1
  obtain ⟨B,he,_,_,hn,_⟩ := flight_frame_correction q.1 q.2 had hu hv
  rwa [show flightFramePart q = B from ContinuousLinearMap.ext fun u => (he u).symm]

private theorem frame_shift_gain {b M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M)
    {q : Factor} (h : FlightFrameShift b M q) {z : Amp} (hz : Amplitude z) :
    ‖flightFramePart q (amplitudePoint hz)‖ ≤
      M * normAmp (weightedAmp z (fun k => (1+b*‖k‖)⁻¹)) := by
  let w := fun k : Space3 => (1+b*‖k‖)⁻¹
  have h₁ {f : Amp} (hf : Amplitude f) :=
    flight_frame_gain hb hM q.1 q.2 h.1.1 (h.2 q.2 (by simp)) hf
  have h₂ {f : Amp} (hf : Amplitude f) := flight_frame_gain hb hM q.2 q.1
    (fun u v => (inner_re_symm (𝕜 := ℂ) (q.2 u) v).trans
      ((h.1.1 v u).symm.trans (inner_re_symm (𝕜 := ℂ) (q.1 v) u))) (h.2 q.1 (by simp)) hf
  have hw : Amplitude (weightedAmp z w) := by
    refine weighted_amp_of_bound hz (by unfold w; fun_prop) zero_le_one fun k => ?_
    have h₀ : 1 ≤ 1+b*‖k‖ := le_add_of_nonneg_right (mul_nonneg hb (norm_nonneg _))
    change |(1+b*‖k‖)⁻¹| ≤ 1
    rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h₀))]
    exact inv_le_one_of_one_le₀ h₀
  have he : weightedAmp (Complex.I • z) w = Complex.I • weightedAmp z w :=
    funext fun k => smul_comm (w k) Complex.I (z k)
  have he' : normAmp (weightedAmp (Complex.I • z) w) = normAmp (weightedAmp z w) := by
    rw [he,← ampLp_norm (amplitude_smul _ hw),ampLp_smul _ hw,norm_smul,
      Complex.norm_I,one_mul,ampLp_norm hw]
  have ha := h₁ (amplitude_smul Complex.I hz)
  have hc := h₂ (amplitude_smul Complex.I hz)
  rw [frame_point_smul Complex.I hz,he'] at ha hc
  exact frame_average_bound (E := amplitudeSpace) (1/4 : ℝ) (by norm_num [Real.norm_eq_abs])
    (h₁ hz) (h₂ hz) ha hc

/-- A finite number of corrections has an inverse differing from the
identity by an operator bounded from the first negative graph to L². -/
theorem flight_frame_adjustment {b M : ℝ} (hb : 0 ≤ b) (hM : 1 ≤ M) (L : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ p : List (Factor), p.length ≤ L → (∀ q ∈ p, FlightFrameShift b M q) →
    ∀ {z : Amp} (hz : Amplitude z),
      ‖p.foldl (fun u q => NormedSpace.exp (-flightFramePart q) u) (amplitudePoint hz) -
        amplitudePoint hz‖ ≤ C * normAmp (weightedAmp z (fun k => (1+b*‖k‖)⁻¹)) := by
  obtain ⟨K,hK,hIter⟩ := flight_frame_iterate (ι := Factor) L hM
  have hM₀ := zero_le_one.trans hM
  refine ⟨K*M,one_le_mul_of_one_le_of_one_le hK hM,?_⟩
  intro p hp h z hz
  rw [mul_assoc]
  exact hIter p flightFramePart hp (fun q hq => frame_shift_norm (h q hq))
    (mul_nonneg hM₀ (Real.sqrt_nonneg _)) (fun q hq => frame_shift_gain hb hM₀ (h q hq) hz)

end QG.Scalar.Fields
