import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitScreenMoving
import QG.Scalar.Fields.Newton.Readings.HighScreenFlow
import QG.Scalar.Fields.Newton.Readings.HighTangentPrefix
import QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCoefficient

/-! Endpoint comparison after restoring the free rotation. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Spectral
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint)
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private closingJet_flight_sub from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

local notation "J[" c "]" => completedSectors.jointEnergy (Constants.hbar c) 1
local notation "EndJ[" c "]" => Module.End ℂ (movingEnergyCore J[c])
local notation "Auto" => Unitary completedHilbert completedHilbert

/-- A residual bound in the backwards free frame controls the physical
forward tangent error at the same signed endpoint. -/
theorem orbit_screen_restore {c : Constants} {t : ℝ} {A : ℝ → EndJ[c]} {V : Auto}
    (H : HighScreenFlow c t A V) {K : ℝ → amplitudeSpace →L[ℝ] amplitudeSpace} {M : ℝ}
    (hM : 0 ≤ M) (hBound : ∀ s ∈ uIcc 0 t, ‖K s‖ ≤ M)
    (hCont : ∀ u, ContinuousOn (fun s => K s u) (uIcc 0 t))
    (hSkew : ∀ s ∈ uIcc 0 t, ∀ u v, (⟪u, K s v⟫_ℂ).im = (⟪v, K s u⟫_ℂ).im)
    (hPaths : ∀ u, ∃ v : ℝ → amplitudeSpace, v 0 = u ∧ v t = H.T u ∧
      ∀ s ∈ uIcc 0 t, HasDerivAt v (K s (v s)) s)
    (hPrefix : ∀ r ∈ uIcc 0 t, ∀ U : amplitudeSpace ≃L[ℝ] amplitudeSpace,
      (∀ u, ∃ v : ℝ → amplitudeSpace, v 0 = u ∧ v r = U u ∧
        ∀ s ∈ uIcc 0 r, HasDerivAt v (K s (v s)) s) → ‖U.toContinuousLinearMap‖ ≤ 2)
    {f : ℝ → Amp} (hf : ∀ q, Amplitude (f q)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : let u (q : ℝ) := amplitudePoint (freeFlight_valid (-H.p q) (hf q))
      ∀ s ∈ uIcc 0 t, ∃ v, HasDerivAt u v s ∧ ‖v - K s (u s)‖ ≤ δ) :
    normAmp (H.tangent.direct (f 0) - f t) ≤ |t| * 2^2 * δ := by
  let u (q : ℝ) := amplitudePoint (freeFlight_valid (-H.p q) (hf q))
  have hCancel (s : ℝ) (hs : s ∈ uIcc 0 t) (a b : amplitudeSpace) :
      (⟪K s a, b⟫_ℂ).im + (⟪a, K s b⟫_ℂ).im = 0 := by
    have hFlip : (⟪K s a, b⟫_ℂ).im = -(⟪b, K s a⟫_ℂ).im :=
      inner_im_symm (𝕜 := ℂ) (K s a) b
    rw [hFlip, hSkew s hs a b, neg_add_cancel]
  have hForward (a : amplitudeSpace) : ∃ v : ℝ → amplitudeSpace, v 0 = a ∧ v t = H.T a ∧
      ∀ s ∈ uIcc 0 t, HasDerivAt v (K s (v s)) s ∧ ‖v s‖ ≤ 2 * ‖a‖ := by
    obtain ⟨v, hv₀, hvt, hv⟩ := hPaths a
    refine ⟨v, hv₀, hvt, fun s hs => ⟨hv s hs, ?_⟩⟩
    simpa only [hv₀] using high_tangent_prefix hM hBound hCont hPrefix hv s hs
  have hError := orbit_screen_moving (u := u) (B := 2) (by norm_num) hδ
    H.symplectic hCancel hForward hu
  have hu₀ : u 0 = amplitudePoint (hf 0) := by
    apply Subtype.ext
    change ampLp (freeFlight (-H.p 0) (f 0)) = ampLp (f 0)
    rw [H.initial, neg_zero, freeFlight_zero]
  let w := (screenTangent H.T H.symplectic).direct (f 0)
  have hw := screenTangent_direct_amplitude H.T H.symplectic (f 0)
  have hScreen : amplitudePoint hw = H.T (u 0) :=
    (screenTangent_direct_point H.T H.symplectic (hf 0)).trans (congrArg H.T hu₀.symm)
  have hRotated : normAmp (w - freeFlight (-H.p t) (f t)) ≤ |t| * 2^2 * δ := by
    have hFlight := freeFlight_valid (-H.p t) (hf t)
    rw [← ampLp_norm (amplitude_sub hw hFlight), ampLp_sub hw hFlight]
    change ‖amplitudePoint hw - u t‖ ≤ _
    rwa [hScreen]
  have hRestore : freeFlight (H.p t) (freeFlight (-H.p t) (f t)) = f t := by
    rw [← freeFlight_add_time, neg_add_cancel, freeFlight_zero]
  change normAmp (freeFlight (H.p t) w - f t) ≤ _
  rw [← hRestore, ← closingJet_flight_sub, normAmp_flight]
  exact hRotated

end QG.Scalar.Dynamics.Einstein
