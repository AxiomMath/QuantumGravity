import QG.Scalar.Dynamics.Einstein.Response.ResponseShareLower
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseRotationBound
import QG.Scalar.Dynamics.Radiation.Shares.BroadHighSteps
import QG.Scalar.Dynamics.Radiation.Shares.BroadSharePrimitive
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadSquareShare
import QG.Scalar.Dynamics.Radiation.Profiles.BroadFlat

/-! Vanishing of the complementary wait coefficient on the lower clock. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Dynamics.Radiation
open Canonical.BH.RegularFlow (coordinates)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open QG.Scalar.Geometry (xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open QG.Scalar.Laboratory (newton_energy_label)
open private normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private idealColourAmp_ae_zero from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar
open private toEnergy_ae_injective toEnergy_zero from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
open private middle_speed_zero from QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedPrice
open private freeFlight_zero_amp from QG.Scalar.Fields.Returns.Laws.ClosingReturnWave
open private flight_congr from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A lower-clock wait has no complementary rotation coefficient, including
when the leading amplitude vanishes almost everywhere. -/
theorem ResponseShareJet.low_complement {c : Constants} {N : ℕ} {W : Windows} {j₀ : ℕ}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) (hw : Scheduled W j₀ w)
    {δ a : ℝ} {L b : ℕ → ℝ} {x : ℕ → Amp} {u : Amp} {v : ℕ → Amp}
    (h : ResponseShareJet c W δ a L b x u v) (hδ : 0 < δ) (ha : 0 < a)
    (hs : SmallSignal L b) (hLow : BroadLowClock c W L x) (T : ℝ) :
    ∀ᶠ n in atTop, broadShareComplement C w (broadShare W δ a (L n) (b n)) (L n) T u =ᵐ[volume] 0 := by
  by_cases hu : 0 < xNorm 0 (toEnergy c u)
  · obtain ⟨K, hK, hLower⟩ := h.lower hδ ha hs hu
    let S (n : ℕ) := 1 + (W.stage (L n^5) : ℝ)
    let E (n : ℕ) := xNorm 1 (toEnergy c (x n))
    change Tendsto (fun n => (E n)^2 * S n) atTop (𝓝 0) at hLow
    have hScale : Tendsto (fun n => (K^2)⁻¹ * ((E n)^2 * S n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hLow.const_mul (K^2)⁻¹
    have hSmall : Tendsto (fun n => (b n)^2 * S n) atTop (𝓝 0) := by
      have hS (n : ℕ) : 0 ≤ S n := by dsimp only [S]; positivity
      refine squeeze_zero' (.of_forall fun n => mul_nonneg (sq_nonneg _) (hS n)) ?_ hScale
      filter_upwards [hLower] with n hn
      have hSquare := pow_le_pow_left₀ (mul_nonneg hK.le (abs_nonneg (b n))) hn.2 2
      rw [mul_pow, sq_abs] at hSquare
      calc
        _ = ((K^2)⁻¹ * (K^2 * (b n)^2)) * S n := by
          rw [← mul_assoc (K^2)⁻¹, inv_mul_cancel₀ (pow_ne_zero 2 hK.ne'), one_mul]
        _ ≤ ((K^2)⁻¹ * (E n)^2) * S n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSquare (by positivity)) (hS n)
        _ = _ := mul_assoc _ _ _
    filter_upwards [broad_square_share hδ ha hs.1 (broad_square_of_soft hSmall)] with n hn
    rw [broadShareComplement, hn, sub_self, zero_smul]
  · have hEnergy := (newton_energy_label c 0 h.linear.1 (h.linear.2 1)).1
    have hNorm : xNorm 0 (toEnergy c u) = 0 := le_antisymm (le_of_not_gt hu) (xNorm_nonneg _ _)
    have hEnergyZero := idealColourAmp_ae_zero (X_zero_iff.mp hEnergy)
      (by simpa only [xNorm_zero_eq_normAmp] using hNorm)
    have huZero : u =ᵐ[volume] (0 : Amp) :=
      toEnergy_ae_injective (c := c) (by simpa only [toEnergy_zero] using hEnergyZero)
    have hWeightZero : normAmp (weightAmp (labelWeight 4) u) = 0 := by
      have he : weightAmp (labelWeight 4) u =ᵐ[volume] (0 : Amp) :=
        huZero.mono fun k hk => by simp only [weightAmp, hk, Pi.zero_apply, smul_zero]
      rw [normAmp_ae_eq he, normAmp_zero]
    have hWeightValid : Amplitude (weightAmp (labelWeight 4) (0 : Amp)) := by
      have he : weightAmp (labelWeight 4) (0 : Amp) = 0 := by
        funext k
        exact smul_zero _
      rw [he]
      exact zero_amplitude
    obtain ⟨K, _, hBound⟩ := response_rotation_bound C hw T
    filter_upwards [hs.1.eventually_ge_atTop 1] with n hl
    let B := broadFreeRotation C w (L n)
    let R (f : Amp) := freeFlight T (B f) - B (freeFlight T f)
    obtain ⟨hX, hClose⟩ := hBound hl h.linear.1 zero_amplitude (h.linear.2 4) hWeightValid
    have hX₀ : X 0 (toEnergy c (R 0)) :=
      (hBound hl zero_amplitude zero_amplitude hWeightValid hWeightValid).1
    have hCoord : coordinates 0 (toEnergy c (R u)) = coordinates 0 (toEnergy c (R 0)) := by
      apply sub_eq_zero.mp
      apply norm_le_zero_iff.mp
      simpa only [sub_zero, hWeightZero, mul_zero] using hClose
    have hEq := toEnergy_ae_injective (Canonical.SmallBranch.ae_eq_of_coordinates_eq hX hX₀ hCoord)
    obtain ⟨I, _, hI⟩ := broad_jet_partition C w hl zero_amplitude
    have hRotation : B 0 =ᵐ[volume] (0 : Amp) := by
      dsimp only [B]
      rw [broadFreeRotation, hI]
      simpa only [smul_zero] using (middle_speed_zero C w I hl).const_smul ((L n)⁻¹ : ℝ)
    have hFlight := flight_congr T hRotation
    rw [freeFlight_zero_amp] at hFlight
    have hZero : R 0 =ᵐ[volume] (0 : Amp) := by
      simpa only [R, freeFlight_zero_amp, sub_zero] using hFlight.sub hRotation
    simpa only [broadShareComplement, R, B, smul_zero] using
      (hEq.trans hZero).const_smul (1 - broadShare W δ a (L n) (b n))

end QG.Scalar.Fields
