import QG.Scalar.Fields.Newton.Readings.HighFlightDerivative
import QG.Scalar.Fields.Newton.Readings.HighTangentTest
import QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
import QG.Scalar.Dynamics.Einstein.MarkedWords.FreeCutTangent

/-! The derivative residual of a comparison path in the rotating screen. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Scalar.Laboratory
open QG.Scalar.Geometry (amplitudePoint amplitudeSpace)
open Geometry.Dirichlet (amplitude_norm_of_order x_sub)
open private flight_moving_of_smooth flight_point_derivative from QG.Scalar.Fields.Newton.Readings.HighFlightDerivative
open private ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private flight_add from QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait
open private flight_congr from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private freeFlight_real_smul from QG.Scalar.Dynamics.Einstein.MarkedWords.FreeCutTangent

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- In the inverse free-flight frame, the signed clock term cancels the
free part of the tangent generator, leaving the first-order energy error. -/
theorem orbit_screen_rotate (c : Constants) {s rate : ℝ} {p : ℝ → ℝ}
    {R : ValidAmp → Amp} {K : amplitudeSpace →L[ℝ] amplitudeSpace}
    (hp : HasDerivAt p rate s)
    (hK : ∀ x : ValidAmp, (K (amplitudePoint x.2)).1 =
      ampLp ((-1/c.hbar : ℝ) • highFlightDirection (p s) R x))
    {f : ℝ → Amp} (hf : ∀ q, Amplitude (f q)) (hs : SmoothEnergy (f s))
    {D W : Amp} (hD : X 1 D) (hW : X 1 W)
    (hd : HasDerivAt (fun q => ampLp (f q)) (ampLp ((-1/c.hbar : ℝ) • newtonSignedLabel c D)) s)
    (hWLabel : newtonSignedLabel c W =ᵐ[volume]
      rate • newtonSignedLabel c (toEnergy c (f s)) + R ⟨f s, hf s⟩) :
    let u (q : ℝ) := amplitudePoint (freeFlight_valid (-p q) (hf q))
    ∃ v, HasDerivAt u v s ∧ ‖v - K (u s)‖ ≤ |-1/c.hbar| * Real.sqrt c.hbar * xNorm 1 (D - W) := by
  intro u
  let a : ℝ := -1/c.hbar
  let t := -p s
  let j := freeFlight t (f s)
  let response := R ⟨f s, hf s⟩
  let g := a • newtonSignedLabel c D
  let k := a • freeFlight t response
  let vel := (-rate) • vectorField j + freeFlight t g
  let err := freeFlight t (a • newtonSignedLabel c (D - W))
  have hg : Amplitude g := line_valid (amplitude_smul Complex.I (high_toEnergy_one c hD).1) a
  have hJ : Amplitude (vectorField j) :=
    (amplitude_norm_of_order (newton_vector_smooth (fun m => freeFlight_X t (hs m)) 0)).1
  have hVel : Amplitude vel := amplitude_add (line_valid hJ (-rate)) (freeFlight_valid t hg)
  have hScale : a * c.hbar = -1 := div_mul_cancel₀ (-1) c.quantum.ne'
  have hScaleC : (a : ℂ) * (c.hbar : ℂ) = -1 := by exact_mod_cast hScale
  have hFreeAt : a • newtonSignedLabel c (toEnergy c (f s)) = vectorField (f s) := by
    rw [newton_signed_label_free]
    funext x i
    simp only [QG.Scalar.Integration.ordinaryFreeEnergyLinearLabel, QG.Scalar.Integration.freeEnergyFrequency, weightAmp,
      vectorField, Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
    calc
      _ = ((a : ℂ) * (c.hbar : ℂ)) * (Complex.I * (‖x‖ : ℂ) * f s x i) := by ring
      _ = _ := by rw [hScaleC]; ring
  have hFree : a • freeFlight t (newtonSignedLabel c (toEnergy c (f s))) = vectorField j := by
    rw [← freeFlight_real_smul, hFreeAt]
    funext x i
    simp only [j, freeFlight, vectorField]
    ring
  have hWFlight : freeFlight t (a • newtonSignedLabel c W) =ᵐ[volume] rate • vectorField j + k := by
    have h := flight_congr t (hWLabel.const_smul a)
    change freeFlight t (a • newtonSignedLabel c W) =ᵐ[volume]
      freeFlight t (a • (rate • newtonSignedLabel c (toEnergy c (f s)) + response)) at h
    rwa [smul_add, smul_comm a rate, flight_add, freeFlight_real_smul t rate,
      freeFlight_real_smul t a (newtonSignedLabel c (toEnergy c (f s))), hFree,
      freeFlight_real_smul t a response] at h
  have hDiff : a • newtonSignedLabel c (D - W) = g - a • newtonSignedLabel c W := by
    funext x
    simp only [g, newtonSignedLabel, toEnergy, weightedAmp, Pi.smul_apply, Pi.sub_apply, smul_sub]
  have hFlightSub (b d : Amp) : freeFlight t (b - d) = freeFlight t b - freeFlight t d := by
    funext x i
    simp only [freeFlight, Pi.sub_apply, mul_sub]
  have hError : err =ᵐ[volume] vel - k := by
    dsimp only [err]
    rw [hDiff, hFlightSub]
    filter_upwards [hWFlight] with x hx
    change freeFlight t g x - freeFlight t (a • newtonSignedLabel c W) x =
      (-rate) • vectorField j x + freeFlight t g x - k x
    rw [hx]
    simp only [Pi.add_apply, Pi.smul_apply, neg_smul]
    abel
  obtain ⟨hEnergy, hEnergyNorm⟩ := high_toEnergy_one c (x_sub hD hW)
  have hSigned : Amplitude (newtonSignedLabel c (D - W)) := amplitude_smul Complex.I hEnergy
  have hErr : Amplitude err := freeFlight_valid t (line_valid hSigned a)
  have hKValid : Amplitude k := by
    apply amplitude_of_ae_eq (amplitude_sub hVel hErr)
    filter_upwards [hError] with x hx
    change vel x - err x = k x
    rw [hx, Pi.sub_apply, sub_sub_cancel]
  let x : ValidAmp := ⟨j, freeFlight_valid t (hf s)⟩
  have hUndo : freeFlight (p s) j = f s := by
    dsimp only [j, t]
    rw [← freeFlight_add_time, neg_add_cancel, freeFlight_zero]
  have hInput : (⟨freeFlight (p s) x.1, freeFlight_valid (p s) x.2⟩ : ValidAmp) = ⟨f s, hf s⟩ :=
    Subtype.ext hUndo
  have hKu : (K (u s)).1 = ampLp k := by
    change (K (amplitudePoint x.2)).1 = _
    rw [hK x, highFlightDirection, hInput]
  refine ⟨amplitudePoint hVel, ?_, ?_⟩
  · exact flight_point_derivative (fun q => freeFlight_valid (-p q) (hf q)) hVel
      (flight_moving_of_smooth hp.neg hf hs hg hd)
  · change ‖ampLp vel - (K (u s)).1‖ ≤ _
    rw [hKu, ← ampLp_sub hVel hKValid, ampLp_norm (amplitude_sub hVel hKValid),
      normAmp_ae_eq hError.symm]
    change normAmp (freeFlight t (a • newtonSignedLabel c (D - W))) ≤ _
    rw [normAmp_flight, ← ampLp_norm (line_valid hSigned a), ampLp_real_smul hSigned,
      norm_smul, Real.norm_eq_abs, newtonSignedLabel, ampLp_smul Complex.I hEnergy,
      norm_smul, Complex.norm_I, one_mul, ampLp_norm hEnergy, mul_assoc]
    exact mul_le_mul_of_nonneg_left hEnergyNorm (abs_nonneg a)

end QG.Scalar.Dynamics.Einstein
