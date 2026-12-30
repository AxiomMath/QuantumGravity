import QG.Scalar.Fields.Newton.Evolution.HighCharge
import QG.Scalar.Fields.Newton.Evolution.HighProfileMiss
import QG.Scalar.Fields.Newton.Activation.HighTrialSchedule
import QG.Scalar.Integration.Propagation.RegisteredChosenTrial
import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Geometry.Flow.WordNorm
import QG.Scalar.Dynamics.Radiation.Shares.BroadExcluded

/-! A joint charge cut of the column in the high angular miss. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)
open Canonical.CellRegion (activeSet scale)
open private high_width_miss from QG.Scalar.Fields.Newton.Evolution.HighProfileMiss
open Canonical.RadialDelay (windowSet)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order xNorm_zero_eq_normAmp)
open private broad_wave_mask_of_event from QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadWaveCuts

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- The high angular miss admits a single approximant in the free energy
band, off the radial windows and in the kernel of the actual active projection. -/
theorem high_inactive_cut {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀)
    {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hIntervals : BroadIntervals c S.design.windows L y)
    (h : BroadInputs (base c) L R D v) (k : ℕ) :
    ∀ᶠ n in atTop,
      let d := L n * xNorm 0 (y n) ^ 2
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      L n ^ (99/100 : ℝ) / 4 ≤ d →
      d - ‖L n • flux (y n)‖ ≤ L n ^ (95/100 : ℝ) →
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ (L n ^ k)⁻¹ * D n ∧ ‖z‖ ≤ 2 * D n ∧
        S.fit.region.active z = 0 ∧ (base c).F.energy.P (Icc (d/2) (2*d)) z = z ∧
        ∀ m, ∀ᵐ q ∂volume, (base c).F.wave m z q ≠ 0 → q ∉ windowSet c S.design.windows m := by
  classical
  have hp : (0 : ℝ) < (↑(k+1) : ℝ) := by positivity
  have miss := high_width_miss S.fit.region (by
    intro B hB
    filter_upwards [(high_trial_schedule trial.stages).taper hB (by norm_num : (0:ℝ) < 1/100)]
      with L taper i hi hR
    exact taper _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) hR (trial.stages.count i hi))
  have hWide := hL.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/100))
    |>.eventually_ge_atTop 8)
  filter_upwards [hL.eventually_ge_atTop 3, h.1, hy.smooth, hy.small.eventually_le_const one_pos,
    hWide, hL.eventually miss,
    h.excluded hL hy hIntervals S.fit.region.carrierStart hp, high_charge_cut hL ⟨hy.smooth,hy.bounded,hy.size⟩ h (k+1)]
    with n hLarge hRange hSmooth hSmall hWide hOutside hExcluded hCharge
  intro d u hd hGap
  let l := L n
  let P₀ := l • flux (y n)
  let w := l ^ (9/10 : ℝ)
  let ε := (l ^ (k+1))⁻¹ * D n
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 3).trans hLarge
  have hl₀ := zero_lt_one.trans_le hl₁
  have hD : 0 ≤ D n := (norm_nonneg _).trans hRange.2.2
  have hε : 0 ≤ ε := mul_nonneg (inv_nonneg.mpr (pow_nonneg hl₀.le _)) hD
  have hSmall₀ : xNorm 0 (y n) ≤ 1 := by
    rw [xNorm_zero_eq_normAmp]
    exact (amplitude_norm_of_order (hSmooth.1 1)).2.trans hSmall
  have hdMax : d ≤ 2 * l := by
    have hSquare : xNorm 0 (y n) ^ 2 ≤ 1 :=
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hSmall₀ 2).trans_eq (one_pow _)
    exact (mul_le_of_le_one_right hl₀.le hSquare).trans (by linarith only [hl₀])
  have hSlack : w ≤ d/2 := by
    have hPay : 8 * w ≤ l ^ (99/100 : ℝ) := calc
      _ ≤ l ^ (9/100 : ℝ) * w :=
        mul_le_mul_of_nonneg_right hWide (Real.rpow_nonneg hl₀.le _)
      _ = _ := by unfold w; rw [← Real.rpow_add hl₀]; norm_num
    linarith only [hPay, hd]
  obtain ⟨x, hx, hxSupport⟩ := hExcluded
  obtain ⟨t, ht, _, htSupport⟩ := hCharge
  have hx' : ‖u-x‖ ≤ ε := by
    simpa only [ε, l, Real.rpow_neg hl₀.le, Real.rpow_natCast] using hx
  have hu : ‖u‖ ≤ D n :=
    (LinearIsometryEquiv.norm_map
      (pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))) (v n)).trans_le hRange.2.2
  have hxNorm : ‖x‖ ≤ 2 * D n := by
    have hDecay : ε ≤ D n := mul_le_of_le_one_left hD
      ((inv_le_one₀ (pow_pos hl₀ _)).mpr (one_le_pow₀ hl₁))
    calc
      ‖x‖ ≤ ‖x-u‖ + ‖u‖ := (norm_le_insert' x u).trans_eq (add_comm _ _)
      _ ≤ ε + D n := add_le_add (by rwa [norm_sub_rev]) hu
      _ ≤ _ := by linarith only [hDecay]
  let J : Set Four := {p | |p.1-d| ≤ w ∧ ‖p.2-P₀‖ ≤ w}
  let E := (completedSectors.fock c.hbar).charge
  have hJ : MeasurableSet J :=
    (measurableSet_le (measurable_fst.sub_const d).abs measurable_const).inter
      (measurableSet_le (measurable_snd.sub_const P₀).norm measurable_const)
  have hMask : BroadWaveMask (fun _ q => freeTotal c.hbar q ∈ J) (E.P J) :=
    broad_wave_mask_of_event (Events.contract ⟨E.P, E.unit, E.symm, E.inter⟩ hJ)
      (fun z m => (completedSectors.fock c.hbar).particles J hJ m z)
  obtain ⟨hNear, hNorm, hSupport⟩ := hMask.join hx' (show ‖u-t‖ ≤ ε from ht) htSupport
  let z := E.P J x
  have hErr : ‖u-z‖ ≤ (L n ^ k)⁻¹ * D n := calc
    _ ≤ 3*ε := hNear.trans_eq (by ring)
    _ ≤ l*ε := mul_le_mul_of_nonneg_right hLarge hε
    _ = _ := by
      change l * ((l ^ (k+1))⁻¹ * D n) = (l ^ k)⁻¹ * D n
      rw [pow_succ, mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hl₀.ne', one_mul]
  have hMiss (m : ℕ) (q : Shell m) (hq : freeTotal c.hbar q ∈ J) :
      q ∉ activeSet c S.design.windows S.fit.region.profiles S.blocks.a
        S.fit.region.carrierStart S.blocks.trialPower m :=
    hOutside d P₀ hd hdMax hGap m q hq.1 hq.2
  have hInactive : S.fit.region.active z = 0 := by
    apply completedSectors.ext
    intro m
    have hWave := S.fit.region.wave m z
    change completedSectors.wave m (S.fit.region.active z) =ᵐ[volume] (fun q =>
      if q ∈ activeSet c S.design.windows S.fit.region.profiles S.blocks.a
        S.fit.region.carrierStart S.blocks.trialPower m
      then completedSectors.wave m z q else 0) at hWave
    have hZero : completedSectors.wave m (0 : completedHilbert.E) =ᵐ[volume] 0 := by
      simpa using completedSectors.wave_smul m (0 : ℂ) z
    filter_upwards [hWave, hSupport m, hZero] with q hWave hs hZero
    refine hWave.trans (Eq.trans ?_ hZero.symm)
    split
    · rename_i hIn
      by_contra hn
      exact (hMiss m q (hs hn).1) hIn
    · rfl
  let I := Icc (d/2) (2*d)
  have hBand (m : ℕ) (q : Shell m) (hq : freeTotal c.hbar q ∈ J) :
      (freeTotal c.hbar q).1 ∈ I := by
    have hTime := abs_le.mp hq.1
    have hw : 0 ≤ w := Real.rpow_nonneg hl₀.le _
    exact ⟨by linarith only [hTime.1, hSlack], by linarith only [hTime.2, hSlack, hw]⟩
  have hFixed : (base c).F.energy.P I z = z := by
    apply completedSectors.ext
    intro m
    filter_upwards [(broad_wave_energy c (I := I) measurableSet_Icc).2 z m, hSupport m]
      with q hWave hs
    by_cases hq : (freeTotal c.hbar q).1 ∈ I
    · exact hWave.1 hq
    · have hZero : completedSectors.wave m z q = 0 := by
        by_contra hn
        exact hq (hBand m q (hs hn).1)
      exact (hWave.2 hq).trans hZero.symm
  refine ⟨z, hErr, hNorm.trans hxNorm, hInactive, hFixed, fun m => ?_⟩
  filter_upwards [hSupport m, hxSupport m] with q hs hx hn
  exact fun hIn => hx (hs hn).2 (Or.inl hIn)

end QG.Scalar.Fields
