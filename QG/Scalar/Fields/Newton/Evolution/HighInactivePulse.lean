import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadActiveWait
import QG.Scalar.Dynamics.Einstein.Fluctuations.DriftWeight

/-! The active-wait coefficient at an almost everywhere zero first amplitude. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private normAmp_ae_eq normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private freeFlight_zero_amp from QG.Scalar.Fields.Returns.Laws.ClosingReturnWave
open private flight_congr from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private broad_free_drift_eq from QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreePrimitive
open private idealColourAmp_ae_zero from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem inactive_flight_ae_zero (T : ℝ) {f : Amp} (hf : f =ᵐ[volume] 0) :
    freeFlight T f =ᵐ[volume] 0 := by
  simpa only [freeFlight_zero_amp] using flight_congr T hf

private theorem inactive_drift_ae_zero {c : Constants} (B : Shear c) {l : ℝ} (hl : 1 ≤ l)
    {f : Amp} (hf : Amplitude f) (hZero : f =ᵐ[volume] 0) :
    broadFreeDrift B l f =ᵐ[volume] 0 := by
  obtain ⟨_, _, hDrift⟩ := kick_drift_weight B 0
  have hInput : weightAmp (labelWeight 2) f =ᵐ[volume] (0 : Amp) :=
    hZero.mono fun k hk => by simp only [weightAmp, hk, Pi.zero_apply, smul_zero]
  have hValid := (amplitude_congr hInput).mpr zero_amplitude
  rw [broad_free_drift_eq B hl]
  obtain ⟨_, hWeighted, hBound⟩ := hDrift (zero_lt_one.trans_le hl) hf hValid
  have hNorm : normAmp (weightAmp (labelWeight 0)
      (responseLargeKickCenterLabel B (zero_lt_one.trans_le hl) f - f)) = 0 := by
    have hNonneg : 0 ≤ normAmp (weightAmp (labelWeight 0)
        (responseLargeKickCenterLabel B (zero_lt_one.trans_le hl) f - f)) := Real.sqrt_nonneg _
    refine le_antisymm ?_ hNonneg
    simpa only [normAmp_ae_eq hInput, normAmp_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero] using hBound
  filter_upwards [idealColourAmp_ae_zero hWeighted hNorm] with k hk
  change (labelWeight 0 k : ℂ) •
    (responseLargeKickCenterLabel B (zero_lt_one.trans_le hl) f - f) k = 0 at hk
  have hWeight : 0 < labelWeight 0 k := by unfold labelWeight; positivity
  exact (smul_eq_zero.mp hk).resolve_left (Complex.ofReal_ne_zero.mpr hWeight.ne')

private theorem inactive_rotation_ae_zero {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) {l : ℝ} (hl : 1 ≤ l) {f : Amp} (hf : Amplitude f)
    (hZero : f =ᵐ[volume] 0) :
    broadFreeRotation C w l f =ᵐ[volume] 0 := by
  obtain ⟨I, _, hI⟩ := broad_jet_partition C w hl hf
  have hl₀ := zero_lt_one.trans_le hl
  let hLab := dilate_valid hl₀ (line_valid hf l)
  have hLabNorm : normAmp (dilate l (l • f)) = 0 := by
    rw [normAmp_dilate hl₀, normAmp_real_smul l hf, normAmp_ae_eq hZero, normAmp_zero, mul_zero]
  have hShell (i : ℕ) : newtonCubicVelocity C w i hl hf =ᵐ[volume] (0 : Amp) := by
    let R := newtonCubicBlock C w i
    have hAmp := idealColourVelocity_amplitude completedSectors c R hLab
    apply idealColourAmp_ae_zero (dilate_valid (inv_pos.mpr hl₀) hAmp)
    change normAmp (dilate l⁻¹ (idealColourVelocity completedSectors c R hLab)) = 0
    rw [normAmp_dilate (inv_pos.mpr hl₀)]
    have hNonneg : 0 ≤ normAmp (idealColourVelocity completedSectors c R hLab) :=
      Real.sqrt_nonneg _
    refine le_antisymm ?_ hNonneg
    simpa only [hLabNorm, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      idealColourVelocity_norm completedSectors c R hLab
  have hSpeed : middleSpeed C w I hl hf =ᵐ[volume] (0 : Amp) := by
    filter_upwards [(Finset.eventually_all I).mpr fun i _ => hShell i] with k hk
    simp only [middleSpeed, Finset.sum_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun i hi => hk i hi
  rw [broadFreeRotation, hI]
  simpa only [smul_zero] using hSpeed.const_smul (l⁻¹ : ℝ)

/-- Free flight supplies the active-wait coefficient error when the first amplitude
vanishes almost everywhere. The shear and rotation terms vanish on both sides of the flight. -/
theorem high_inactive_pulse {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {B : Shear c} {e : Canonical.Background (base c)}
    {L b : ℕ → ℝ} {x : ℕ → Amp} {u p : Amp}
    (hC : PulseCoefficientLimit e w completedSectors (newtonCubicContact C w) B)
    (hL : Tendsto L atTop atTop) (W : Windows) (δ a T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (he : amplitude c.hbar z = u)
    (hp : Canonical.ReturnWave e (closingPulse c T z hz) p) (hu : u =ᵐ[volume] 0) :
    let y (n : ℕ) := freeFlight T (x n)
    BroadCoefficientError c (fun n =>
      toEnergy c (((b n)^2)⁻¹ • (y n - freeFlight T (x n)) -
        (1 - broadShare W δ a (L n) (b n)) •
          (p - (freeFlight T (broadFreeDrift B (L n) u) -
            broadFreeDrift B (L n) (freeFlight T u))))) := by
  have huAnn : Annular u := he ▸ hz
  have hFree := inactive_flight_ae_zero T hu
  have hFreeValid := freeFlight_valid T huAnn.1
  have hPrimitive {l : ℝ} (hl : 1 ≤ l) {f : Amp} (hf : Amplitude f)
      (hZero : f =ᵐ[volume] 0) : broadFreePrimitive C w B l f =ᵐ[volume] 0 := by
    simpa only [broadFreePrimitive, add_zero] using
      (inactive_drift_ae_zero B hl hf hZero).add (inactive_rotation_ae_zero C w hl hf hZero)
  have hPulseZero : ∀ᶠ l : ℝ in atTop,
      pulseCoefficient w completedSectors (newtonCubicContact C w) B T u l =ᵐ[volume] 0 := by
    filter_upwards [eventually_ge_atTop 1, broad_free_primitive_flight C w B T huAnn]
      with l hl hFlight
    refine hFlight.symm.trans ?_
    have hDiff : freeFlight T (broadFreePrimitive C w B l u) -
        broadFreePrimitive C w B l (freeFlight T u) =ᵐ[volume] 0 := by
      simpa only [sub_self] using
        (inactive_flight_ae_zero T (hPrimitive hl huAnn.1 hu)).sub
          (hPrimitive hl hFreeValid hFree)
    filter_upwards [hDiff] with k hk
    simp only [toEnergy, weightedAmp, hk, Pi.zero_apply, smul_zero]
  let r (l : ℝ) := toEnergy c p -
    pulseCoefficient w completedSectors (newtonCubicContact C w) B T u l
  have hReturn : ∀ᶠ l : ℝ in atTop, toAmp c (r l) =ᵐ[volume] p := by
    filter_upwards [hPulseZero] with l hl
    have hEq : r l =ᵐ[volume] toEnergy c p := by
      simpa only [r, sub_zero] using (Filter.EventuallyEq.rfl.sub hl :
        toEnergy c p - pulseCoefficient w completedSectors (newtonCubicContact C w) B T u l
          =ᵐ[volume] toEnergy c p - 0)
    have hAmpEq : toAmp c (r l) =ᵐ[volume] toAmp c (toEnergy c p) :=
      hEq.mono fun k hk => by simp only [toAmp, weightedAmp, hk]
    exact hAmpEq.trans (toAmp_toEnergy c p)
  obtain ⟨hValid, hLimit⟩ := hC T z hz hp 0
  simp only [he] at hValid hLimit
  have hpValid : Amplitude p := by
    obtain ⟨l, hl, hEq⟩ := (hValid.and hReturn).exists
    exact (amplitude_congr hEq).mp hl.1
  have hpNorm : normAmp p = 0 := by
    have hNonneg : 0 ≤ normAmp p := Real.sqrt_nonneg _
    refine le_antisymm ?_ hNonneg
    apply ge_of_tendsto hLimit
    filter_upwards [hReturn] with l hl
    change normAmp p ≤ normAmp (toAmp c (r l)) + xNorm 0 (r l)
    rw [normAmp_ae_eq hl]
    exact le_add_of_nonneg_right (Geometry.xNorm_nonneg 0 _)
  have hpZero := idealColourAmp_ae_zero hpValid hpNorm
  dsimp only
  apply (BroadCoefficientError.zero c).congr
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  have hIn := inactive_flight_ae_zero T (inactive_drift_ae_zero B hn huAnn.1 hu)
  have hOut := inactive_drift_ae_zero B hn hFreeValid hFree
  filter_upwards [hpZero, hIn, hOut] with k hk hi ho
  simp only [toEnergy, weightedAmp, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, sub_self,
    hk, hi, ho, smul_zero]

end QG.Scalar.Fields
