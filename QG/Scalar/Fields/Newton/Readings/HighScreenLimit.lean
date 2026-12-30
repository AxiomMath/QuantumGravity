import QG.Scalar.Fields.Returns.Sharp.SharpClosingContinuity
import QG.Scalar.Dynamics.Einstein.Transport.OrbitDirectNet
import QG.Scalar.Dynamics.Einstein.MarkedWords.ScreenTangent
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCoefficient

/-! Strong comparison of the physical cut tangent with a moving free flight. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein
open QG.Scalar.Geometry (AmpCore amplitudeSpace amplitudePoint tangentComp tangentId
  TangentBound)
open QG.Scalar.Geometry.DifferenceProof (mapValid)
open private norm_add_le_amp from QG.Scalar.Geometry.Flow.Composition
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private screen_forward_norm from QG.Scalar.Dynamics.Einstein.MarkedWords.ScreenTangent
open private closingJet_flight_sub from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

/-- Inverse tests on the smooth core give the direct comparison on fixed
annular labels. The moving clocks need only have vanishing difference. -/
theorem high_screen_limit {c : Constants} {W : ℕ → Tangent} {p s : ℕ → ℝ}
    {T : ℕ → amplitudeSpace ≃L[ℝ] amplitudeSpace}
    (hT : ∀ n u v, (⟪T n u, T n v⟫_ℂ).im = (⟪u, v⟫_ℂ).im)
    (hW : ∀ᶠ n in atTop, W n = tangentComp (screenTangent (T n) (hT n)) (freeCutTangent (p n)))
    (hBound : ∀ᶠ n in atTop, ‖(T n).symm.toContinuousLinearMap‖ ≤ 2)
    (hp : Tendsto (fun n => p n - s n) atTop (𝓝 0))
    (hTest : ∀ y, ∀ hy : AmpCore c y,
      Tendsto (fun n => ‖(T n).symm (amplitudePoint hy.2) - amplitudePoint hy.2‖) atTop (𝓝 0)) :
    ∀ g, Annular g → Tendsto (fun n => normAmp ((W n).direct g - freeFlight (s n) g)) atTop (𝓝 0) := by
  classical
  let R (n : ℕ) := if ‖(T n).symm.toContinuousLinearMap‖ ≤ 2 then screenTangent (T n) (hT n)
    else tangentId
  have hScreen (n : ℕ) (hn : ‖(T n).symm.toContinuousLinearMap‖ ≤ 2) :
      R n = screenTangent (T n) (hT n) := ite_eq_left hn
  have hR (n : ℕ) : TangentBound 2 (R n) := by
    by_cases hn : ‖(T n).symm.toContinuousLinearMap‖ ≤ 2
    · rw [hScreen n hn]
      exact screenTangent_bound (T n) (hT n) (by norm_num) hn
    · rw [show R n = tangentId from ite_eq_right hn]
      refine ⟨by norm_num, fun f _ => ?_⟩
      have h : normAmp f ≤ 2 * normAmp f :=
        le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num)
      exact ⟨h, h⟩
  have hCore (y : Amp) (hy : AmpCore c y) :
      Tendsto (fun n => normAmp ((R n).direct (toAmp c y) - toAmp c y)) atTop (𝓝 0) := by
    have hyValid : Amplitude (toAmp c y) := hy.2
    let u := amplitudePoint hyValid
    refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) ?_
      (by simpa only [mul_zero] using (hTest y hy).const_mul 2)
    filter_upwards [hBound] with n hn
    change normAmp ((R n).direct (toAmp c y) - toAmp c y) ≤ 2 * ‖(T n).symm u - u‖
    rw [hScreen n hn]
    have hValid := screenTangent_direct_amplitude (T n) (hT n) (toAmp c y)
    rw [← ampLp_norm (amplitude_sub hValid hyValid), ampLp_sub hValid hyValid]
    change ‖amplitudePoint hValid - u‖ ≤ 2 * ‖(T n).symm u - u‖
    rw [screenTangent_direct_point (T n) (hT n) hyValid,
      show T n u - u = T n (u - (T n).symm u) by rw [map_sub, (T n).apply_symm_apply],
      norm_sub_rev ((T n).symm u) u]
    exact ((T n).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((screen_forward_norm (T n) (hT n)).trans hn) (norm_nonneg _))
  intro g hg
  have hFixed : Tendsto (fun n => normAmp ((R n).direct g - g)) atTop (𝓝 0) := by
    simpa only [freeFlight_zero] using
      (orbit_direct_net (t := fun _ => 0) (a := fun _ => g) hR
        (fun y hy => by simpa only [freeFlight_zero] using hCore y hy) (fun _ => hg.1)
        (by simpa only [Set.range_const] using totallyBounded_singleton (ampLp g)))
  have hDate : Tendsto (fun n => normAmp (freeFlight (p n - s n) g - g)) atTop (𝓝 0) := by
    apply (ampLp_tendsto (fun n => freeFlight_valid (p n - s n) hg.1) hg.1).mp
    change Tendsto ((fun q : ℝ => ampLp (freeFlight q g)) ∘ fun n => p n - s n)
      atTop (𝓝 (ampLp g))
    simpa only [freeFlight_zero] using (annular_freeFlight_continuous hg).continuousAt.tendsto.comp hp
  refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) ?_
    (by simpa only [add_zero] using hFixed.add hDate)
  filter_upwards [hW, hBound] with n hEq hn
  have hDirect : (W n).direct g = freeFlight (p n) ((R n).direct g) := by
    rw [hEq, hScreen n hn]
    rfl
  rw [hDirect]
  let A := freeFlight (p n) ((R n).direct g)
  let B := freeFlight (p n) g
  let C := freeFlight (s n) g
  have hA : Amplitude A := freeFlight_valid _ (mapValid (R n).continuous.1 hg.1)
  have hB : Amplitude B := freeFlight_valid _ hg.1
  have hC : Amplitude C := freeFlight_valid _ hg.1
  calc
    normAmp (A - C) ≤ normAmp (A - B) + normAmp (B - C) := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le_amp (amplitude_sub hA hB) (amplitude_sub hB hC)
    _ = normAmp ((R n).direct g - g) + normAmp (freeFlight (p n - s n) g - g) := by
      dsimp only [A, B, C]
      rw [← closingJet_flight_sub, normAmp_flight]
      have hTime : freeFlight (p n) g = freeFlight (s n) (freeFlight (p n - s n) g) := by
        rw [← freeFlight_add_time, sub_add_cancel]
      rw [hTime, ← closingJet_flight_sub, normAmp_flight]

end QG.Scalar.Fields
