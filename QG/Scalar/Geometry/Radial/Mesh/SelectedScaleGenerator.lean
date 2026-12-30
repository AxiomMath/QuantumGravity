import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import QG.Scalar.Integration.Calibration.SelectedScalePointLimit
import QG.Scalar.Geometry.Normalization.ContinuationScaleLabelWeights
import QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
import QG.Scalar.Geometry.MassVariation.SelectedDilationPacketSlope
import QG.Witness.Flags

/-! The two-sided scale generator on the literal radial continuation. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson
open Canonical.BH.FractionSymbol (scalar)
open QG.Scalar.Integration (continuation_compact_physicalEnergy_dilation_moment_twoSided
  continuation_physicalEnergy_dilation_limit continuation_physicalEnergy_dilation_quotient_measurable)
open private physicalEnergy physicalEnergy_eq from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private radialDecayWeight radialDecayWeight_integrable
  from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierEuler
open private bracket_ge_one from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
open private amplitudeScaleQuotient energy_orbit
  from QG.Scalar.Geometry.Normalization.ContinuationScaleLabelWeights
open private amplitude_congr normAmp_congr L2Limit_congr from QG.Scalar.Geometry.Spacetime.Restart

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

private def scalarFibre (z : Space3 → ℂ) : Amp := fun k i =>
  i.elim (fun _ => 0) (fun _ => z k)

private theorem scalarFibre_amplitude {z : Space3 → ℂ} (hz : MemLp z 2 volume) :
    Amplitude (scalarFibre z) := by
  refine ⟨?_, .of_forall fun _ => by simp [Screen, scalarFibre, tt]⟩
  intro i
  rcases i with i | ⟨⟩
  · exact zero_amplitude.1 sc
  · exact hz

private theorem scalarFibre_norm {z : Space3 → ℂ} (hz : MemLp z 2 volume) :
    normAmp (scalarFibre z) = Real.sqrt (∫ k, ‖z k‖ ^ 2) := by
  have hs : scalar (scalarFibre z) = scalarFibre z := by
    funext k i
    rcases i with i | ⟨⟩ <;> rfl
  rw [← hs, normAmp_scalar_eq_lpNorm (scalarFibre_amplitude hz)]
  change lpNorm z 2 volume = _
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hz.aestronglyMeasurable,
    ENNReal.toReal_ofNat, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

private theorem moment_to_bracket {m : ℕ} {C D : ℝ} {k : Space3} {z : ℂ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (h₀ : ‖z‖ ≤ C) (h₁ : ‖k‖ ^ m * ‖z‖ ≤ D) :
    bracket k ^ m * ‖z‖ ≤ 2 ^ m * (C + D) := by
  have h (r : ℝ) (hr : 0 ≤ r) (hbr : bracket k ≤ 2 * r)
      (h : r ^ m * ‖z‖ ≤ C + D) : bracket k ^ m * ‖z‖ ≤ 2 ^ m * (C + D) := by
    calc
      _ ≤ (2 * r) ^ m * ‖z‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hbr _) (norm_nonneg _)
      _ ≤ _ := by rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left h (by positivity)
  by_cases hk : ‖k‖ ≤ 1
  · apply h 1 zero_le_one
    · unfold bracket
      apply (Real.sqrt_le_iff).2
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hk (norm_nonneg k)]
    · simpa using h₀.trans (le_add_of_nonneg_right hD)
  · apply h ‖k‖ (norm_nonneg _)
    · unfold bracket
      apply (Real.sqrt_le_iff).2
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hk) (norm_nonneg k)]
    · exact h₁.trans (le_add_of_nonneg_left hC)

private theorem radialDecayWeight_nonneg (k : Space3) : 0 ≤ radialDecayWeight k := by
  unfold radialDecayWeight
  positivity

private theorem radialDecayWeight_le_one (k : Space3) : radialDecayWeight k ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (bracket_ge_one k))

private theorem radialDecayWeight_memLp : MemLp radialDecayWeight 2 (volume : Measure Space3) := by
  apply (memLp_two_iff_integrable_sq radialDecayWeight_integrable.aestronglyMeasurable).2
  refine radialDecayWeight_integrable.mono'
    (radialDecayWeight_integrable.aestronglyMeasurable.pow 2) (.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_of_le_one_left (radialDecayWeight_nonneg k) (radialDecayWeight_le_one k)

private def scaleAmplitudeEnvelope (k : Space3) : ℝ :=
  (Real.sqrt (units.hbar * ‖k‖))⁻¹ * radialDecayWeight k

private theorem scaleAmplitudeEnvelope_memLp : MemLp scaleAmplitudeEnvelope 2 volume := by
  have hm : AEStronglyMeasurable scaleAmplitudeEnvelope (volume : Measure Space3) :=
    ((Real.continuous_sqrt.comp (continuous_const.mul continuous_norm)).measurable.inv
      |>.aestronglyMeasurable).mul radialDecayWeight_integrable.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).2
  have hsq (k : Space3) :
      scaleAmplitudeEnvelope k ^ 2 = (units.hbar * ‖k‖)⁻¹ * radialDecayWeight k ^ 2 := by
    rw [scaleAmplitudeEnvelope, mul_pow, inv_pow,
      Real.sq_sqrt (mul_nonneg units.quantum.le (norm_nonneg k))]
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : Space3) 1)]
  apply IntegrableOn.union
  · refine integrableOn_ball_of_norm_le_rpow (C := units.hbar⁻¹) (α := 1)
      (by norm_num [Space3]) (by norm_num [Space3]) (.of_forall fun k => ?_) (hm.pow 2)
    rw [Real.norm_of_nonneg (sq_nonneg _), hsq, mul_inv_rev,
      Real.rpow_neg (norm_nonneg k), Real.rpow_one, mul_comm ‖k‖⁻¹]
    exact mul_le_of_le_one_right (mul_nonneg (inv_nonneg.mpr units.quantum.le)
      (inv_nonneg.mpr (norm_nonneg k)))
      (pow_le_one₀ (radialDecayWeight_nonneg _) (radialDecayWeight_le_one _))
  · refine ((radialDecayWeight_memLp.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
      ).const_mul units.hbar⁻¹).integrableOn.mono' (hm.pow 2).restrict ?_
    refine (ae_restrict_iff' measurableSet_ball.compl).2 (.of_forall fun k hk => ?_)
    have hn : 1 ≤ ‖k‖ := le_of_not_gt (fun h => hk (mem_ball_zero_iff.mpr h))
    rw [Real.norm_of_nonneg (sq_nonneg _), hsq, mul_inv_rev,
      Real.norm_of_nonneg (radialDecayWeight_nonneg k), mul_comm ‖k‖⁻¹, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _)
      (inv_le_one_of_one_le₀ hn)) (inv_nonneg.mpr units.quantum.le)

private theorem scalar_secant_of_continuation {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {h : ℝ} (hh : 0 < 1 + h) :
    amplitudeScaleQuotient (A.y t) h =ᵐ[volume]
      scalarFibre (fun k => (Real.sqrt (units.hbar * ‖k‖))⁻¹ •
        dilationSpectrumQuotient (physicalEnergy (A.y t)) (1 + h) k) := by
  let y := A.y t
  have hd := Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hh.ne'
  filter_upwards [(A.lift t).1, hd.ae (A.lift t).1, physicalEnergy_eq A t,
    hd.ae (physicalEnergy_eq A t), Measure.ae_ne (volume : Measure Space3) (0 : Space3)]
    with k hk hdk hS hdS hkn
  funext i
  rcases i with ⟨j,l⟩ | ⟨⟩
  · have hdk' : y ((1+h) • k) (tt j l) = 0 := hdk j l
    have hk' : y k (tt j l) = 0 := hk j l
    change amplitudeScaleQuotient y h k (tt j l) = 0
    simp [amplitudeScaleQuotient, dilate, toAmp, weightedAmp, hk', hdk']
  · change amplitudeScaleQuotient y h k sc = (Real.sqrt (units.hbar * ‖k‖))⁻¹ •
      dilationSpectrumQuotient (physicalEnergy y) (1+h) k
    have hs : 0 < Real.sqrt (units.hbar * ‖k‖) :=
      Real.sqrt_pos.mpr (mul_pos units.quantum (norm_pos_iff.mpr hkn))
    have hcentral : toEnergy units (toAmp units y) k sc = y k sc := by
      simp only [toEnergy, toAmp, weightedAmp, Pi.smul_apply, smul_smul,
        mul_inv_cancel₀ hs.ne', one_smul]
    have henergy :
        toEnergy units (amplitudeScaleQuotient y h) k sc =
          dilationSpectrumQuotient (physicalEnergy y) (1 + h) k := by
      rw [dilationSpectrumQuotient, add_sub_cancel_left, hS, hdS]
      simpa only [amplitudeScaleQuotient, toEnergy, weightedAmp, Pi.smul_apply,
        Pi.sub_apply, smul_sub, smul_comm (Real.sqrt (units.hbar * ‖k‖)) h⁻¹] using
        congrArg (h⁻¹ • ·) (congrArg₂ (· - ·) (energy_orbit y hh hkn sc) hcentral)
    rw [← henergy]
    simp only [toEnergy, weightedAmp, Pi.smul_apply, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- The actual two-sided amplitude generator exists on every selected date.
Its energy has every finite weighted order, with a uniform bound at each
order on compact date sets. -/
theorem continuation_selected_scaleGenerator {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) :
    ∃ v : ℝ → Amp,
      (∀ t, scaleGen (toAmp units (A.y t)) (v t) ∧ SmoothEnergy (toEnergy units (v t))) ∧
      ∀ (K : Set ℝ), IsCompact K → ∀ m : ℕ, ∃ C ≥ 0,
        ∀ t ∈ K, xNorm m (toEnergy units (v t)) ≤ C := by
  choose z hm hlimit using continuation_physicalEnergy_dilation_limit A
  let V (t : ℝ) (k : Space3) := (Real.sqrt (units.hbar * ‖k‖))⁻¹ • z t k
  let v (t : ℝ) := scalarFibre (V t)
  have hE (t : ℝ) (m : ℕ) :
      xWeight m (toEnergy units (v t)) =ᵐ[volume]
        scalarFibre (fun k => bracket k ^ m • z t k) := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    have hs : 0 < Real.sqrt (units.hbar * ‖k‖) :=
      Real.sqrt_pos.mpr (mul_pos units.quantum (norm_pos_iff.mpr hk))
    funext i
    rcases i with i | ⟨⟩
    · simp [toEnergy, xWeight, weightedAmp, v, scalarFibre]
    · simp only [toEnergy, xWeight, weightedAmp, v, scalarFibre, V, Pi.smul_apply,
        Sum.elim_inr, smul_smul (Real.sqrt (units.hbar * ‖k‖)), mul_inv_cancel₀ hs.ne', one_smul]
  have hMeasV (t : ℝ) : AEStronglyMeasurable (V t) volume :=
    ((Real.continuous_sqrt.comp (continuous_const.mul continuous_norm)).measurable.inv
      |>.aestronglyMeasurable).smul (hm t)
  have hMeasW (t : ℝ) (m : ℕ) :
      AEStronglyMeasurable (fun k => bracket k ^ m • z t k) volume :=
    ((((continuous_const.add (continuous_norm.pow 2)).sqrt).pow m).aestronglyMeasurable).smul (hm t)
  have hFamily (K : Set ℝ) (hK : IsCompact K) (m : ℕ) :
      ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ k ≠ (0 : Space3),
        ‖bracket k ^ m • z t k‖ ≤ C * radialDecayWeight k ∧
        ∀ L ∈ Icc (1/2 : ℝ) 2, L ≠ 1 →
          ‖bracket k ^ m • dilationSpectrumQuotient (physicalEnergy (A.y t)) L k‖ ≤
            C * radialDecayWeight k := by
    obtain ⟨C,hC,h₀⟩ := continuation_compact_physicalEnergy_dilation_moment_twoSided A hK 0
    obtain ⟨D,hD,h₁⟩ := continuation_compact_physicalEnergy_dilation_moment_twoSided A hK (m+4)
    refine ⟨2^(m+4)*(C+D), by positivity, fun t ht k hk => ?_⟩
    have hConvert (w : ℂ) (hCw : ‖w‖ ≤ C) (hDw : ‖k‖ ^ (m+4) * ‖w‖ ≤ D) :
        ‖bracket k ^ m • w‖ ≤ 2^(m+4)*(C+D) * radialDecayWeight k := by
      rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ bracket k ^ m from pow_nonneg (Real.sqrt_nonneg _) m),
        radialDecayWeight, ← div_eq_mul_inv, le_div_iff₀ (by unfold bracket; positivity)]
      simpa only [pow_add, mul_right_comm] using moment_to_bracket hC hD hCw hDw
    constructor
    · exact hConvert (z t k)
        (by simpa only [pow_zero, one_mul] using (h₀ t ht k hk).2 (z t k) (hlimit t k hk))
        ((h₁ t ht k hk).2 (z t k) (hlimit t k hk))
    · intro L hL hne
      exact hConvert (dilationSpectrumQuotient (physicalEnergy (A.y t)) L k)
        (by simpa only [pow_zero, one_mul] using (h₀ t ht k hk).1 L hL hne)
        ((h₁ t ht k hk).1 L hL hne)
  have hWeighted (K : Set ℝ) (hK : IsCompact K) (m : ℕ) :
      ∃ C ≥ (0 : ℝ), ∀ t ∈ K, X m (toEnergy units (v t)) ∧
        xNorm m (toEnergy units (v t)) ≤ C := by
    obtain ⟨C,hC,hBound⟩ := hFamily K hK m
    let w (t : ℝ) (k : Space3) := bracket k ^ m • z t k
    let E (k : Space3) := C * radialDecayWeight k
    have hM : MemLp E 2 volume := radialDecayWeight_memLp.const_mul C
    refine ⟨lpNorm E 2 volume, lpNorm_nonneg, fun t ht => ?_⟩
    have hb : ∀ᵐ k ∂(volume : Measure Space3), ‖w t k‖ ≤ ‖E k‖ := by
      filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
      exact (hBound t ht k hk).1.trans_eq
        (Real.norm_of_nonneg (mul_nonneg hC (radialDecayWeight_nonneg k))).symm
    have hw : MemLp (w t) 2 volume :=
      hM.mono (hMeasW t m) hb
    refine ⟨(amplitude_congr (hE t m)).2 (scalarFibre_amplitude hw), ?_⟩
    rw [xNorm, normAmp_congr (hE t m), scalarFibre_norm hw,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hM.aestronglyMeasurable,
      ENNReal.toReal_ofNat, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
    refine Real.sqrt_le_sqrt (integral_mono_ae (hw.integrable_norm_pow (by decide))
      (hM.integrable_norm_pow (by decide)) ?_)
    exact hb.mono fun _ h => pow_le_pow_left₀ (norm_nonneg _) h _
  refine ⟨v, fun t => ⟨?_,fun m => ?_⟩, fun K hK m => ?_⟩
  · let q (h : ℝ) (k : Space3) := (Real.sqrt (units.hbar * ‖k‖))⁻¹ •
        dilationSpectrumQuotient (physicalEnergy (A.y t)) (1+h) k
    let l := 𝓝[≠] (0 : ℝ)
    obtain ⟨C,hC,hBound⟩ := hFamily {t} isCompact_singleton 0
    let E (k : Space3) := C * scaleAmplitudeEnvelope k
    have hM : MemLp E 2 volume := scaleAmplitudeEnvelope_memLp.const_mul C
    have hAbs (k : Space3) : ‖E k‖ = C * scaleAmplitudeEnvelope k :=
      Real.norm_of_nonneg (mul_nonneg hC (mul_nonneg (by positivity) (radialDecayWeight_nonneg k)))
    have hScale (f : Space3 → ℂ) (k : Space3) (hf : ‖f k‖ ≤ C * radialDecayWeight k) :
        ‖(Real.sqrt (units.hbar * ‖k‖))⁻¹ • f k‖ ≤ ‖E k‖ := by
      rw [hAbs, norm_smul, Real.norm_of_nonneg (by positivity), scaleAmplitudeEnvelope, mul_left_comm C]
      exact mul_le_mul_of_nonneg_left hf (by positivity)
    have hV : ∀ᵐ k ∂(volume : Measure Space3), ‖V t k‖ ≤ ‖E k‖ := by
      filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
      apply hScale
      simpa using (hBound t (by simp) k hk).1
    have hVmem : MemLp (V t) 2 volume := hM.mono (hMeasV t) hV
    have hIncr : Tendsto (fun h : ℝ => 1+h) l (𝓝[≠] (1 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
      · have hc : ContinuousAt (fun h : ℝ => 1+h) 0 :=
          (continuous_const.add continuous_id).continuousAt
        simpa only [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact fun he => hh (Set.mem_singleton_iff.mpr (by
          have hEq : 1 + h = (1 : ℝ) := Set.mem_singleton_iff.mp he
          linarith))
    have hRange : ∀ᶠ h in l, 1+h ∈ Icc (1/2 : ℝ) 2 ∧ 1+h ≠ 1 :=
      (hIncr.mono_right nhdsWithin_le_nhds).eventually
        (Icc_mem_nhds (by norm_num) (by norm_num)) |>.and (hIncr.eventually self_mem_nhdsWithin)
    have hQ (h : ℝ) : AEStronglyMeasurable (q h) volume :=
      ((Real.continuous_sqrt.comp (continuous_const.mul continuous_norm)).measurable.inv
        |>.aestronglyMeasurable).smul
        ((continuation_physicalEnergy_dilation_quotient_measurable A t _).aestronglyMeasurable)
    have hQBound : ∀ᶠ h in l, ∀ᵐ k ∂(volume : Measure Space3), ‖q h k‖ ≤ ‖E k‖ := by
      filter_upwards [hRange] with h hh
      filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
      apply hScale
      simpa using (hBound t (by simp) k hk).2 (1+h) hh.1 hh.2
    have hQmem : ∀ᶠ h in l, MemLp (q h) 2 volume := hQBound.mono fun h hh => hM.mono (hQ h) hh
    have hDom : ∀ᶠ h in l, ∀ᵐ k ∂(volume : Measure Space3),
        ‖q h k - V t k‖ ≤ 2 * ‖E k‖ := by
      filter_upwards [hQBound] with h hh
      filter_upwards [hh,hV] with k hk hvk
      calc
        _ ≤ ‖q h k‖ + ‖V t k‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have hLim : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun h => q h k - V t k) l (𝓝 0) := by
      filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
      have h := (tendsto_const_nhds (x := (Real.sqrt (units.hbar * ‖k‖))⁻¹)).smul
        ((hlimit t k hk).comp hIncr)
      have h' : Tendsto (fun h => q h k) l (𝓝 (V t k)) := h
      simpa only [sub_self] using h'.sub_const (V t k)
    have hInt := QG.Witness.flagIntegral hM
      (e := fun h k => q h k - V t k)
      (.of_forall fun h => ((hQ h).sub (hMeasV t)).norm.pow 2) hDom hLim
    apply L2Limit_congr (f := fun h => scalarFibre (q h)) (u := v t) (v := v t) ?_ EventuallyEq.rfl
    · refine ⟨scalarFibre_amplitude hVmem, hQmem.mono (fun _ => scalarFibre_amplitude), ?_⟩
      have hSqrt : Tendsto (fun h => Real.sqrt (∫ k, ‖q h k - V t k‖ ^ 2)) l (𝓝 0) := by
        simpa only [Real.sqrt_zero] using hInt.sqrt
      refine hSqrt.congr' ?_
      filter_upwards [hQmem] with h hh
      rw [show scalarFibre (q h) - v t = scalarFibre (q h - V t) by
        funext k i; rcases i with i | ⟨⟩ <;> simp [v, scalarFibre],
        scalarFibre_norm (hh.sub hVmem)]
      rfl
    · filter_upwards [hRange] with h hh
      exact (scalar_secant_of_continuation A t (by linarith [hh.1.1])).symm
  · obtain ⟨_,_,h⟩ := hWeighted {t} isCompact_singleton m
    exact (h t (by simp)).1
  · obtain ⟨C,hC,h⟩ := hWeighted K hK m
    exact ⟨C,hC,fun t ht => (h t ht).2⟩

namespace Dirichlet

open Canonical.BH.Calibration

/-- On compact tested dates the signed classical packet slope uses the
generator of the actual selected fields. The only price on the multiplier
is a compact-date bound. -/
theorem continuation_selected_packetSlope {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) :
    ∃ v : ℝ → Amp,
      (∀ a, scaleGen (toAmp units (A.y a)) (v a) ∧ SmoothEnergy (toEnergy units (v a))) ∧
      ∀ {K S : Set ℝ}, IsCompact K → ∀ (M : ∀ a, Branch (A.y a) (A.a a))
        (c : ℝ → ℝ) {C : ℝ}, 0 ≤ C →
      (∀ a ∈ K, a ∈ S → (M a).lift = A.solve a) →
      (∀ a ∈ K, a ∈ S → |c a| ≤ C) →
      ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ a ∈ K, a ∈ S →
        |R^2 * ((M a).energy (packet (A.y a) (c a • v a) (R⁻¹^2)) -
          (M a).energy (A.y a)) - c a * (M a).energy (A.y a)| ≤ ε := by
  obtain ⟨v,hv,hB⟩ := continuation_selected_scaleGenerator A
  refine ⟨v,hv,fun {K S} hK M c {C} hC hSelected hLoad => ?_⟩
  obtain ⟨B,_,hB⟩ := hB K hK 6
  exact continuation_selected_scaleGen_packetSlope_uniform A hK M v c (S := S) hC hSelected
    (fun a _ _ => (hv a).1) (fun a _ _ => (hv a).2) hLoad (fun a ha _ => hB a ha)

end Dirichlet
end QG.Scalar.Geometry
