import QG.Scalar.Dynamics.Radiation.Shares.BroadHighSteps
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareScale
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadSquareShare
import QG.Scalar.Dynamics.Radiation.Profiles.BroadFlat
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadShareFlight

/-! The complementary wait increment vanishes in the lower-clock regime. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering
open Canonical.RadialDelay (Windows)
open private middle_speed_zero from QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedPrice
open private freeFlight_zero_amp from QG.Scalar.Fields.Returns.Laws.ClosingReturnWave
open private flight_congr from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem BroadShareExpansion.low_complement {c : Constants} {N : ℕ}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) {W : Windows} {δ a : ℝ}
    {L b : ℕ → ℝ} {x : ℕ → Amp} {u : Amp} {v : ℕ → Amp}
    (h : BroadShareExpansion c W δ a L b x u v) (hδ : 0 < δ) (ha : 0 < a)
    (hs : SmallSignal L b) (hLow : BroadLowClock c W L x) (T : ℝ) :
    ∀ᶠ n in atTop, broadShareComplement C w (broadShare W δ a (L n) (b n)) (L n) T u =ᵐ[volume] 0 := by
  by_cases hu : u = 0
  · subst u
    filter_upwards [hs.1.eventually_ge_atTop 1] with n hl
    obtain ⟨I, _, hI⟩ := broad_jet_partition C w hl zero_amplitude
    have hRotation : broadFreeRotation C w (L n) 0 =ᵐ[volume] 0 := by
      rw [broadFreeRotation, hI]
      simpa only [smul_zero] using (middle_speed_zero C w I hl).const_smul ((L n)⁻¹ : ℝ)
    have hFlight := flight_congr T hRotation
    rw [freeFlight_zero_amp] at hFlight
    rw [broadShareComplement, freeFlight_zero_amp]
    simpa only [sub_zero, smul_zero] using
      (hFlight.sub hRotation).const_smul (1-broadShare W δ a (L n) (b n))
  · obtain ⟨K, hK, hLower⟩ := h.lower hδ ha hs hu
    let S (n : ℕ) := 1 + (W.stage (L n^5) : ℝ)
    let E (n : ℕ) := xNorm 1 (toEnergy c (x n))
    change Tendsto (fun n => (E n)^2 * S n) atTop (𝓝 0) at hLow
    have hScale : Tendsto (fun n => (K^2)⁻¹ * ((E n)^2 * S n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hLow.const_mul (K^2)⁻¹
    have hSmall : Tendsto (fun n => (b n)^2 * S n) atTop (𝓝 0) := by
      refine squeeze_zero' (.of_forall fun n => mul_nonneg (sq_nonneg _) (by dsimp only [S]; positivity))
        ?_ hScale
      filter_upwards [hLower] with n hn
      have hSquare := pow_le_pow_left₀ (mul_nonneg hK.le (abs_nonneg (b n))) hn.2 2
      rw [mul_pow, sq_abs] at hSquare
      have hS : 0 ≤ S n := by dsimp only [S]; positivity
      calc
        _ = ((K^2)⁻¹ * (K^2 * (b n)^2)) * S n := by
          rw [← mul_assoc (K^2)⁻¹, inv_mul_cancel₀ (pow_ne_zero 2 hK.ne'), one_mul]
        _ ≤ ((K^2)⁻¹ * (E n)^2) * S n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSquare (by positivity)) hS
        _ = _ := mul_assoc _ _ _
    filter_upwards [broad_square_share hδ ha hs.1 (broad_square_of_soft hSmall)] with n hn
    rw [broadShareComplement, hn, sub_self, zero_smul]

end QG.Scalar.Dynamics.Radiation
