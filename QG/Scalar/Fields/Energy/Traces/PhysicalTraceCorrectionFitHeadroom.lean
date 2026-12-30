import QG.Scalar.Fields.Energy.Traces.PhysicalTraceCorrectionActiveTail
import QG.Scalar.Fields.Energy.Traces.RegularClips
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarCountScaleLaunch
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledDates
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockActivationCaps
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionWeightedLabel

/-! The paid activation row bounds the physical displacement before the fit
is specified. Only the edge inequalities of the chosen windows are needed. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Canonical.BH QG.Scalar.Geometry
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Integration (ScheduleInputs)
open NativeFractionFit (launchCentres)
open PhysicalEnergyWindow PhysicalCorrectionWeightedLabel NativeCoherentPlane
open private activation_relative_le_dyad cap_subpower_shifted from
  QG.Scalar.Geometry.CalibrationNative.PhysicalClockActivationCaps
open private count_dilate_real_smul count_launch_dilation_pos from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarCountScaleLaunch
open private additiveSpectrum from QG.Scalar.Geometry.CalibrationNative.PhysicalEnergyWindow
open private amplitudeLabel_norm from
  QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionWeightedLabel
open private plane complexDirs dirs_valid dirs_norm dirPrice_nonneg plane_valid from
  QG.Scalar.Geometry.CalibrationNative.NativeCoherentPlane
open private normAmp_weighted_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private tubeRatio_subpower_add tubeRatio_subpower_const tubeRatio_subpower_mul from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

/-- A subpower mean allowance on the original active list, uniform over
both signs and both paths. It uses only the paid order-zero reference row. -/
theorem physicalTrace_registeredCorrection_fit_mean_cap (c : Constants) {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (s : Schedule)
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 0 j
      (r j ^ ScheduleInputs.exponent (s.m j))) :
    ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧ subpower atTop r (fun j => M j + 1) 0 ∧
      ∀ P : FittedPath s a, ∀ᶠ R : ℝ in atTop, ∀ y ∈ launchCentres P R,
        ∀ j, active R j →
          let f := r j • dilate (length c (r j)) (native R j y)
          Amplitude f ∧ additiveCentreMean (activeWeight c s j) f ≤ M j := by
  let C (j : ℕ) := r (j+4) ^ ScheduleInputs.exponent (s.m (j+4))
  let M (j : ℕ) := 4 * (C j + 1)^2
  refine ⟨M, fun j => by dsimp only [M]; positivity,
    cap_subpower_shifted s 4 (by norm_num), ?_⟩
  intro P
  obtain ⟨b, _, hValid⟩ := launchCentres_clock_energy_floor P
  have hPaid := eventually_active_stage_of_eventually
    (p := fun j _ => ReferenceActivationCost a s 0 (j+4) (C j))
    (((tendsto_add_atTop_nat 4).eventually hCost).mono fun _ h _ _ => h)
  filter_upwards [hValid, hPaid, P.accuracy false 0 0, P.accuracy true 0 0,
    eventually_gt_atTop (0 : ℝ)] with R hValid hPaid hFit₀ hFit₁ hR
  intro y hy j hj f
  obtain ⟨hyE, hyA, _⟩ := hValid y hy
  obtain ⟨i, t, ht, hy⟩ := hy
  have hr : 0 < r j := by unfold r; positivity
  have hRatio₀ : 0 < R / r j := div_pos hR hr
  have hRatio : R / r j ≤ 4 := (div_le_iff₀ hr).2 (by linarith only [hj.1])
  have hShift : 4 * R ≤ r (j+4) := by
    rw [show r (j+4) = 16 * r j by unfold r; rw [pow_add]; ring]
    linarith only [hj.1]
  have hDate : t ∈ Icc 0 (200 * s.h ((j+4)+4)) :=
    ⟨ht.1, ht.2.trans (activation_relative_le_dyad hR s (j := j+4) (k := 4)
      (hShift.trans (pow_right_mono₀ (by norm_num) (by omega))))⟩
  let z := referencePath a i t
  have hz : Amplitude z := (hValid z ⟨i, t, ht, Or.inr rfl⟩).1
  have hRef : normAmp z ≤ C j := by
    rw [← Dirichlet.xNorm_zero_eq_normAmp]
    exact (hPaid j hj i t hDate).2
  have hCentre : normAmp y ≤ C j + 1 := by
    rcases hy with rfl | rfl
    · have hClose : normAmp (P.z i R t - z) ≤ 1 := by
        rw [← Dirichlet.xNorm_zero_eq_normAmp]
        cases i
        · simpa only [z, referencePath, pow_zero, inv_one] using hFit₀ t ht
        · simpa only [z, referencePath, pow_zero, inv_one] using hFit₁ t ht
      have hTriangle := norm_sub_norm_le (ampLp (P.z i R t)) (ampLp z)
      rw [ampLp_norm hyE, ampLp_norm hz, ← ampLp_sub hyE hz,
        ampLp_norm (amplitude_sub hyE hz)] at hTriangle
      linarith only [hClose, hRef, hTriangle]
    · exact hRef.trans (le_add_of_nonneg_right zero_le_one)
  have hL := count_launch_dilation_pos (c := c) hr
  have hCol : f = R • dilate (length c R) (toAmp units y) := by
    have hLength : length c (r j) * (R / r j) = length c R := by
      unfold length
      field_simp
    have hScale : r j * (R / r j) = R := by field_simp
    dsimp only [f, native]
    rw [count_dilate_real_smul, smul_smul, dilate_compose hL hRatio₀, hLength, hScale]
  rw [hCol]
  refine ⟨amplitude_smul (R : ℂ) (dilate_valid (count_launch_dilation_pos hR) hyA),
    (active_weighted_mean_le_energy c s j hR hyE hyA).trans ?_⟩
  exact mul_le_mul hRatio (pow_le_pow_left₀ (Real.sqrt_nonneg _) hCentre 2)
    (sq_nonneg _) (by norm_num)

private theorem active_stage_tilt_small (s : Schedule) (M : ℕ → ℝ)
    (hM : ∀ j, 0 ≤ M j) (hSlow : subpower atTop r (fun j => M j + 1) 0) :
    ∀ᶠ j in atTop, r j * activeWeightBound s j ≤ 1/4 ∧
      r j * activeWeightBound s j * M j ≤ 1/4 := by
  let q (j : ℕ) := r j ^ (1/4 : ℝ)
  have hAt : Tendsto q atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/4 : ℝ))).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  filter_upwards [(s.slow s.band (by simp)).2.1 (1/4) (by norm_num),
    hSlow (1/4) (by norm_num), hAt.eventually_ge_atTop 4] with j hBand hPrice hq
  have hr : 0 < r j := by unfold r; positivity
  have hq₀ : 0 < q j := by linarith
  have hq4 : q j ^ 4 = r j := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
  have hb₀ := ((s.slow s.band (by simp)).2.2 j).le
  have hb : s.band j ≤ q j := (le_abs_self _).trans (by simpa only [q, zero_add] using hBand)
  have hm : M j ≤ q j := by
    have h := (le_abs_self (M j + 1)).trans (by simpa only [q, zero_add] using hPrice)
    linarith only [h]
  have hwt : r j * activeWeightBound s j ≤ 1 / (q j)^2 := by
    calc
      _ = (s.band j)^2 / r j := by unfold activeWeightBound; field_simp
      _ ≤ (q j)^2 / r j := div_le_div_of_nonneg_right (pow_le_pow_left₀ hb₀ hb 2) hr.le
      _ = _ := by rw [← hq4]; field_simp
  have hInv : 1 / q j ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hq
  refine ⟨hwt.trans ?_, ?_⟩
  · apply (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) _)
    nlinarith only [hq, sq_nonneg (q j - 2)]
  · calc
      _ ≤ (1 / (q j)^2) * q j := mul_le_mul hwt hm (hM j) (by positivity)
      _ = 1 / q j := by field_simp
      _ ≤ _ := hInv

/-- A unit allowance at the original narrow edge, together with the
original nesting inequality, gives the same exponential bound at all
three sharp thresholds. Uniform over the amplitudes in the mean ball. -/
theorem physicalTrace_registeredCorrection_three_tails {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    (c : Constants) (s : Schedule) (narrow wide : Plateau) (M : ℕ → ℝ)
    (hM : ∀ j, 0 ≤ M j) (hSlow : subpower atTop r (fun j => M j + 1) 0) :
    ∀ᶠ j in atTop, M j + 1 ≤ narrow.edge j → 2 * narrow.edge j ≤ wide.edge j →
      ∀ (hw : Measurable (activeWeight c s j)) {f : Amp}, Amplitude f →
        additiveCentreMean (activeWeight c s j) f ≤ M j →
        ∀ cap ∈ ({narrow.edge j, wide.edge j - 2 * activeWeightBound s j,
          2 * wide.edge j - activeWeightBound s j} : Set ℝ),
          ‖(additiveSpectrum F (activeWeight c s j) hw).P (Ioi cap) (F.D f F.o)‖ ≤
            Real.exp (-(r j) / 2) := by
  filter_upwards [active_stage_tilt_small s M hM hSlow] with j hj
  intro hN hW hw f hf hMean cap hCap
  have hr : 0 < r j := by unfold r; positivity
  have hr₁ : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hB₀ : 0 ≤ activeWeightBound s j := by unfold activeWeightBound; positivity
  have hB : activeWeightBound s j ≤ 1/4 :=
    (show activeWeightBound s j ≤ r j * activeWeightBound s j from by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hr₁ hB₀).trans hj.1
  have hN₁ : 1 ≤ narrow.edge j := by linarith only [hN, hM j]
  have hCapN : narrow.edge j ≤ cap := by
    simp only [mem_insert_iff, mem_singleton_iff] at hCap
    rcases hCap with rfl | rfl | rfl
    · rfl
    · linarith only [hW, hB, hN₁]
    · linarith only [hW, hB, hN₁]
  have hBounds (k : Space3) := scaledEdge_bounds (s.band j) hr
    (show 0 ≤ frequency c k by unfold frequency Constants.length; positivity)
  have hSmall : 2 * (r j * activeWeightBound s j) ≤ 1 := by linarith only [hj.1]
  refine (physicalTrace_coherent_additive_tail F hw (W := activeWeightBound s j)
    (fun k => (hBounds k).1) (fun k => (hBounds k).2.2) hr.le hSmall hf).trans
      (Real.exp_le_exp.mpr ?_)
  have hd : 1 ≤ cap - additiveCentreMean (activeWeight c s j) f := by linarith
  have ht := mul_le_mul_of_nonneg_left hd hr.le
  have hCloud := (mul_le_mul_of_nonneg_left hMean (mul_nonneg hr.le hB₀)).trans hj.2
  nlinarith only [ht, mul_le_mul_of_nonneg_left hCloud
    (show 0 ≤ 2 * r j by positivity)]

/-- Control of the square-root active mean in the same complex affine
plane and sup norm used to estimate the derivative of the cutoff defects. -/
theorem physicalTrace_registeredCorrection_plane_sqrt_mean {w : Space3 → ℝ}
    (hw : Measurable w) (hw₀ : ∀ k, 0 ≤ w k) {W : ℝ} (hW : ∀ k, w k ≤ W)
    {n : ℕ} {f : Amp} {d : Fin n → Amp} (hf : Amplitude f) (hd : ∀ i, Amplitude (d i))
    (z : Fin n → ℂ) :
    Real.sqrt (additiveCentreMean w (plane f d z)) ≤
      Real.sqrt (additiveCentreMean w f) + Real.sqrt W * (dirPrice d * ‖z‖) := by
  have he := dirs_valid hd z
  have hw' : Measurable (fun k => Real.sqrt (w k)) := Real.continuous_sqrt.measurable.comp hw
  have hBound (k : Space3) : |Real.sqrt (w k)| ≤ Real.sqrt W := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hW k)
  have hDir : ‖weightedLabel hw hW he‖ ≤ Real.sqrt W * (dirPrice d * ‖z‖) := by
    unfold weightedLabel
    rw [amplitudeLabel_norm]
    change normAmp (weightedAmp (complexDirs d z) (fun k => Real.sqrt (w k))) ≤ _
    exact (normAmp_weighted_le he hw' (Real.sqrt_nonneg _) hBound).trans
      (mul_le_mul_of_nonneg_left (dirs_norm hd z) (Real.sqrt_nonneg _))
  unfold plane
  rw [← weightedLabel_norm_sq hw hw₀ hW (amplitude_add hf he),
    ← weightedLabel_norm_sq hw hw₀ hW hf, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), weightedLabel_add hw hW hf he]
  exact (norm_add_le _ _).trans (add_le_add_right hDir _)

/-- Before window installation the same schedule selects both edges before the fitted path.
A reserve of two units leaves a unit margin after allowing a one-unit increase in the
centre mean. -/
theorem physicalTrace_registeredCorrection_fit_plateaux (c : Constants) {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (s : Schedule)
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 0 j
      (r j ^ ScheduleInputs.exponent (s.m j))) :
    ∃ (M : ℕ → ℝ) (narrow wide : Plateau),
      (∀ j, 0 ≤ M j) ∧ subpower atTop r (fun j => M j + 2) 0 ∧
      (∀ j, narrow.edge j = M j + 2 ∧ wide.edge j = 2 * narrow.edge j) ∧
      ∀ P : FittedPath s a, ∀ᶠ R : ℝ in atTop, ∀ y ∈ launchCentres P R,
        ∀ j, active R j →
          let f := r j • dilate (length c (r j)) (native R j y)
          Amplitude f ∧ additiveCentreMean (activeWeight c s j) f ≤ M j := by
  obtain ⟨M, hM, hSlow, hCap⟩ := physicalTrace_registeredCorrection_fit_mean_cap c a s hCost
  have hTwo : subpower atTop r (fun j => M j + 2) 0 := by
    simpa only [add_assoc, one_add_one_eq_two] using
      tubeRatio_subpower_add hSlow (tubeRatio_subpower_const 1)
  let narrow := regularPlateau (fun j => M j + 2) (fun j => by linarith only [hM j]) hTwo
  have hNestSlow := tubeRatio_subpower_mul (tubeRatio_subpower_const 2) narrow.slow
  let wide := regularPlateau (fun j => 2 * narrow.edge j)
    (fun j => mul_pos (by norm_num) (narrow.smooth j).1) hNestSlow
  exact ⟨M, narrow, wide, hM, hTwo, fun _ => ⟨rfl, rfl⟩, hCap⟩

/-- A two-unit reserve at the narrow edge covers the original three
sharp tails on the perturbation ball, with one unit still available
above the perturbed mean. -/
theorem physicalTrace_registeredCorrection_plane_three_tails {H : Hilbert} {hbar : ℝ}
    (F : Fock H hbar) (c : Constants) (s : Schedule) (narrow wide : Plateau) (M : ℕ → ℝ)
    (hM : ∀ j, 0 ≤ M j) (hSlow : subpower atTop r (fun j => M j + 2) 0) :
    ∀ᶠ j in atTop, M j + 2 ≤ narrow.edge j → 2 * narrow.edge j ≤ wide.edge j →
      ∀ (hw : Measurable (activeWeight c s j)) {n : ℕ} {f : Amp} {d : Fin n → Amp},
        Amplitude f → (∀ i, Amplitude (d i)) → additiveCentreMean (activeWeight c s j) f ≤ M j →
        ∀ z : Fin n → ℂ, dirPrice d * ‖z‖ ≤ 1/4 →
          ∀ cap ∈ ({narrow.edge j, wide.edge j - 2 * activeWeightBound s j,
            2 * wide.edge j - activeWeightBound s j} : Set ℝ),
            ‖(additiveSpectrum F (activeWeight c s j) hw).P (Ioi cap)
              (F.D (plane f d z) F.o)‖ ≤ Real.exp (-(r j) / 2) := by
  let B j := M j + 1
  have hB (j : ℕ) : 0 ≤ B j := by dsimp only [B]; linarith only [hM j]
  have hPaid : subpower atTop r (fun j => B j + 1) 0 := by
    simpa only [B, add_assoc, one_add_one_eq_two] using hSlow
  filter_upwards [active_stage_tilt_small s B hB hPaid,
    physicalTrace_registeredCorrection_three_tails F c s narrow wide B hB hPaid] with j hTilt hTail
  intro hN hW hw n f d hf hd hCenter z hz cap hCap
  have hr : 0 < r j := by unfold r; positivity
  have hr₁ : 1 ≤ r j := one_le_pow₀ (by norm_num)
  let W := activeWeightBound s j
  have hW₀ : 0 ≤ W := by dsimp only [W, activeWeightBound]; positivity
  have hW₁ : W ≤ 1/4 := (show W ≤ r j * W by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr₁ hW₀).trans hTilt.1
  have hWM : W * M j ≤ 1/4 := by
    calc
      _ ≤ W * B j := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hW₀
      _ ≤ r j * W * B j := by
        rw [mul_assoc]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hr₁ (mul_nonneg hW₀ (hB j))
      _ ≤ _ := hTilt.2
  have hRoot : Real.sqrt W * Real.sqrt (M j) ≤ 1/2 := by
    rw [← Real.sqrt_mul hW₀]
    exact (Real.sqrt_le_sqrt hWM).trans_eq (by
      rw [show (1/4 : ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hh (k : Space3) := scaledEdge_bounds (s.band j) hr
    (show 0 ≤ frequency c k by unfold frequency Constants.length; positivity)
  have hp : Real.sqrt (additiveCentreMean (activeWeight c s j) (plane f d z)) ≤
      Real.sqrt (M j) + Real.sqrt W * (1/4) :=
    (physicalTrace_registeredCorrection_plane_sqrt_mean hw (fun k => (hh k).1)
      (fun k => (hh k).2.2) hf hd z).trans
      (add_le_add (Real.sqrt_le_sqrt hCenter) (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)))
  have hMean₀ : 0 ≤ additiveCentreMean (activeWeight c s j) (plane f d z) := by
    rw [← weightedLabel_norm_sq hw (fun k => (hh k).1) (fun k => (hh k).2.2) (plane_valid hf hd z)]
    positivity
  have hMean : additiveCentreMean (activeWeight c s j) (plane f d z) ≤ B j := by
    have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hp 2
    rw [Real.sq_sqrt hMean₀] at hSq
    have hWMul := Real.sq_sqrt hW₀
    have hMRoot := Real.sq_sqrt (hM j)
    dsimp only [B]
    nlinarith only [hSq, hWMul, hMRoot, hRoot, hW₁]
  exact hTail (by simpa only [B, add_assoc, one_add_one_eq_two] using hN)
    hW hw (plane_valid hf hd z) hMean cap hCap

end QG.Scalar.Fields
