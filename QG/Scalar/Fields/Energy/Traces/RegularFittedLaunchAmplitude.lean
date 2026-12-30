import QG.Scalar.Geometry.CalibrationNative.PhysicalClockOccupationBudget

/-! The polynomial infrared slope pays both ordinary launch bounds. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry
open ScalarModel.BH (Schedule activation r units decay)
open QG.Canonical.BH (Continuation FittedPath native launchData)
open QG.Canonical.BH.FractionSymbol (scalar)
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Integration (ScheduleInputs)
open private normAmp_congr from QG.Scalar.Geometry.Spacetime.Restart
open private toAmp_zero from QG.Scalar.Fields.Operators.Restart
open private dilate_one_eq from QG.Scalar.Geometry.Normalization.PriorGaussianWhiteLaw
open private smooth_amplitude from QG.Scalar.Geometry.CalibrationNative.NativePreparedScalarCurrent
open private exists_activation_upper_dyad from QG.Scalar.Geometry.CalibrationNative.PhysicalClockActivationEnergy
open private activation_relative_le_dyad from QG.Scalar.Geometry.CalibrationNative.PhysicalClockActivationCaps
open private normAmp_add_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.AmplitudeEvolution
open private normAmp_scalar_part_le from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option maxHeartbeats 900000

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The reference's paid spatial decay bounds its low-frequency ordinary
amplitude by a square-root frequency gain on the full physical screen. -/
private theorem regularReference_lowAmplitude_le :
    ∃ K ≥ (0 : ℝ), ∀ (A : Continuation g J) (t : ℝ) {B ρ : ℝ},
      0 ≤ B → 0 < ρ → ρ ≤ 1 → (∀ n ≤ 2, decay (A.y t) n B) →
      normAmp (lowAmplitude ρ (toAmp units (A.y t))) ≤ K * B * Real.sqrt ρ := by
  obtain ⟨C, hC, hFourier⟩ := continuation_native_radial_euler_of_decay
    (P := P) (δ := δ) (J := J) (g := g)
  let H := (Real.sqrt units.hbar)⁻¹
  let Q := lpNorm (shellMajorant 0) 2 volume
  refine ⟨H * C * Q, mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hC)
    lpNorm_nonneg, fun A t B ρ hB hρ hρ₁ hDecay => ?_⟩
  obtain ⟨F, hF, hNative⟩ := hFourier A t hB (hDecay 0 (by decide))
    (hDecay 1 (by decide)) (hDecay 2 (by decide))
  let f := toAmp units (A.y t)
  have hf : Amplitude f := (A.lift t).2.2.1
  have hScalar : lowAmplitude ρ f =ᵐ[volume] scalar (lowAmplitude ρ f) := by
    filter_upwards [(A.lift t).1] with k hk
    funext i
    rcases i with ⟨i,j⟩ | ⟨⟩
    · have hz : A.y t k (Sum.inl (i,j)) = 0 := hk i j
      by_cases h : ‖k‖ < ρ
      · simp [lowAmplitude, scalar, h, f, toAmp, weightedAmp, hz]
      · simp [lowAmplitude, scalar, h]
    · rfl
  have hA : ScalarModel.BH.active 1 0 := by norm_num [ScalarModel.BH.active, r]
  let M := H * C * B * Real.sqrt ρ
  have hM : 0 ≤ M := by dsimp [M, H]; positivity
  have hBound : ∀ᵐ k ∂(volume : Measure Space3),
      ‖lowAmplitude ρ f k sc‖ ≤ ‖M • shellMajorant 0 k‖ := by
    filter_upwards [hNative 1 0 hA, Measure.ae_ne (volume : Measure Space3) (0 : Space3)]
      with k hk hne
    have hx : 0 < ‖k‖ := norm_pos_iff.mpr hne
    rw [norm_smul, Real.norm_of_nonneg hM,
      Real.norm_of_nonneg (shellMajorant_nonneg 0 k)]
    by_cases hl : ‖k‖ < ρ
    · have h2 : ‖k‖ ≤ 2 / (2 : ℝ) ^ (0 : ℕ) := by
        norm_num
        exact hl.le.trans (hρ₁.trans (by norm_num))
      simp only [lowAmplitude, mem_ofPred_eq, hl, indicator_of_mem, shellMajorant, h2, ite_true]
      simp only [native,r,pow_zero,div_one,dilate_one_eq,one_smul,one_pow,one_mul,one_div] at hk
      change ‖toAmp units (A.y t) k sc‖ ≤ M * (1 / ‖k‖)
      rw [hk, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hInv : (Real.sqrt ‖k‖)⁻¹ = Real.sqrt ‖k‖ / ‖k‖ := by
        have hs := Real.sqrt_pos.2 hx
        apply (eq_div_iff hx.ne').2
        calc
          _ = (Real.sqrt ‖k‖)⁻¹ * (Real.sqrt ‖k‖)^2 := by rw [Real.sq_sqrt hx.le]
          _ = _ := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      calc
        _ ≤ (H * (Real.sqrt ‖k‖)⁻¹) * (C * B) := by
          exact mul_le_mul_of_nonneg_left ((hF ‖k‖ hx).2.1) (by positivity)
        _ = (H * C * B * Real.sqrt ‖k‖) * (1 / ‖k‖) := by rw [hInv]; ring
        _ ≤ _ := by dsimp only [M]; gcongr
    · rw [lowAmplitude, indicator_of_notMem (show k ∉ {k : Space3 | ‖k‖ < ρ} from hl),
        Pi.zero_apply, norm_zero]
      exact mul_nonneg hM (shellMajorant_nonneg 0 k)
  rw [normAmp_congr hScalar, normAmp_scalar_eq_lpNorm (lowAmplitude_valid ρ hf)]
  calc
    _ ≤ lpNorm (fun k => M • shellMajorant 0 k) 2 volume := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toNNReal_mono ((shellMajorant_mem 0).const_smul M).eLpNorm_ne_top
        (eLpNorm_mono_ae ((lowAmplitude_valid ρ hf).1 sc).aestronglyMeasurable hBound)
    _ = _ := by
      change lpNorm (M • shellMajorant 0) 2 volume = _
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hM]
      dsimp only [M, Q]
      ring

/-- A single stage-polynomial low-frequency slope on the original fitted
Hamiltonian gives the full ordinary fitted/reference difference at rate
`R⁻¹`. The common initial datum cancels in the fitted increment; the
reference tails come from the paid decay row. Both launch premises then
follow on the exact moving activation slab. -/
theorem regularFittedPath_launchAmplitude_of_low_slope
    {J : ℝ} {a : QG.Canonical.BH.Pair J} {s : Schedule}
    (P : FittedPath s a)
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 0 j
      (r j ^ ScheduleInputs.exponent (s.m j))) (i : Bool)
    {C : ℝ} (hC : 0 ≤ C) (q : ℕ)
    (hSlope : ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ v, Annular v →
      (∀ k : Space3, ((R ^ (q + 3))⁻¹)^2 / units.hbar ≤ ‖k‖ → v k = 0) →
        ∃ d : ℝ, HasDerivAt
          (fun τ : ℝ => QG.Canonical.BH.fitted s P.symbols R (P.z i R t + τ • toEnergy units v)) d 0 ∧
          |d| ≤ C * R^q * (R ^ (q + 3))⁻¹ * normAmp v) :
    ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      normAmp (toAmp units (P.z i R t - referencePath a i t)) ≤ R⁻¹ ∧
      lpNorm (fun k => toAmp units (P.z i R t - referencePath a i t) k sc) 2 volume ≤ R⁻¹ ∧
      normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath a i t)) + 1 := by
  let A := (a.ref i).evolution
  obtain ⟨K, hK, hReference⟩ := regularReference_lowAmplitude_le
    (P := (a.P i)) (g := (a.ref i).g)
  let B := 8 * K / Real.sqrt units.hbar
  let p := q + 3
  let ρ (R : ℝ) := ((R ^ p)⁻¹)^2 / units.hbar
  let η (R : ℝ) := C * (R ^ (3 : ℕ))⁻¹
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp : p ≠ 0 := by dsimp [p]; omega
  have hCut : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Function.comp_def] using ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hp)).pow 2).div_const units.hbar
  have hPaid := PhysicalNumberWindow.relevant_stage_eventually (L := 1) zero_lt_one hCost
  have hAct := physicalClock_activation_subpower s 1 zero_lt_one
  filter_upwards [P.follows i, P.accuracy i 0 (p+2), hSlope, hPaid, hAct,
    hCut.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop (max 1 (C + 2 * B + 1))] with
    R hMotion hAccuracy hSlope hPaid hAct hρ₁ hR t ht
  have hR₁ : 1 ≤ R := (le_max_left _ _).trans hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  let f (t : ℝ) := toAmp units (P.z i R t)
  let w (t : ℝ) := toAmp units (referencePath a i t)
  let u := P.z i R t - referencePath a i t
  have hf (t : ℝ) (ht : t ∈ Icc 0 (2 * activation s R / R)) : Amplitude (f t) :=
    (hMotion t ht).2.1
  have hw (t : ℝ) : Amplitude (w t) := (A.lift (A.launch 8 + t)).2.2.1
  have ht₀ : (0 : ℝ) ∈ Icc 0 (2 * activation s R / R) := ⟨le_rfl, ht.1.trans ht.2⟩
  have h0 : f 0 = w 0 := by
    dsimp only [f, w]
    rw [P.start]
    simp [launchData, referencePath]
  have hInv : 0 < (R ^ p)⁻¹ := inv_pos.mpr (pow_pos hR₀ _)
  have hρ : 0 < ρ R := div_pos (sq_pos_of_pos hInv) units.quantum
  have hSqrt : Real.sqrt (ρ R) = (R ^ p)⁻¹ / Real.sqrt units.hbar := by
    rw [show ρ R = ((R ^ p)⁻¹)^2 / units.hbar from rfl,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hInv.le]
  have hη : 0 ≤ η R := by dsimp [η]; positivity
  have hTime : t ≤ 2 * R := by
    have hA : activation s R ≤ R ^ (2 : ℕ) := by
      have h := (le_abs_self (activation s R)).trans hAct
      change activation s R ≤ R ^ (1 + 1 : ℝ) at h
      rw [show (1 + 1 : ℝ) = 2 by norm_num] at h
      exact h.trans_eq (Real.rpow_natCast R 2)
    exact ht.2.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (by norm_num : 0 ≤ (2 : ℝ))) hR₀.le).trans_eq (by field_simp))
  have hInc := normAmp_lowAmplitude_increment_le_of_annular_derivative hρ hη hf
    (fun t ht v hv hLow => by
      obtain ⟨d, hd, hdB⟩ := hSlope t ht v hv hLow
      obtain ⟨e, he, he'⟩ := (hMotion t ht).2.2 v hv
      refine ⟨d, (he.congr_deriv (he'.unique hd)).hasDerivWithinAt, hdB.trans_eq ?_⟩
      have hCancel : C * R^q * (R ^ p)⁻¹ = η R := by
        dsimp only [p, η]
        rw [pow_add]
        field_simp
      rw [hCancel]) ht
  have hInc' : normAmp (lowAmplitude (ρ R) (f t - f 0)) ≤ C / R^2 := by
    refine hInc.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hTime hη) (by norm_num : 0 ≤ (2 : ℝ))).trans_eq ?_)
    dsimp only [η]
    field_simp
  obtain ⟨j, hJ, hJ'⟩ := exists_activation_upper_dyad hR₁
  have hDates (u : ℝ) (hu : u ∈ Icc 0 (2 * activation s R / R)) :
      u ∈ Icc 0 (200 * s.h (j+4)) := by
    refine ⟨hu.1, hu.2.trans ?_⟩
    exact activation_relative_le_dyad hR₀ s
      (hK := hJ.trans (pow_right_mono₀ (by norm_num) (show j ≤ j+4 by omega)))
  have hj₁ : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hExp : ScheduleInputs.exponent (s.m j) ≤ 1 := by
    unfold ScheduleInputs.exponent
    apply (div_le_iff₀ (by positivity : 0 < ((s.m j : ℝ) + 16)^2)).2
    nlinarith [Nat.cast_nonneg (α := ℝ) (s.m j)]
  have hRef (t : ℝ) (ht : t ∈ Icc 0 (2 * activation s R / R)) :
      normAmp (lowAmplitude (ρ R) (w t)) ≤ B / R^2 := by
    have hDecay := (hPaid j (by rw [div_one]; linarith) i t (hDates t ht)).1
    have hRow := (Real.rpow_le_rpow_of_exponent_le hj₁ hExp).trans_eq (Real.rpow_one _)
    have hSmall : (R ^ p)⁻¹ ≤ (R ^ (3 : ℕ))⁻¹ :=
      inv_anti₀ (pow_pos hR₀ _) (pow_right_mono₀ hR₁ (by dsimp [p]; omega))
    calc
      _ ≤ K * (r j) * Real.sqrt (ρ R) := hReference A (A.launch 8 + t)
        (zero_le_one.trans hj₁) hρ hρ₁ (fun n hn x l hl => (hDecay n hn x l hl).trans hRow)
      _ ≤ K * (8 * R) * ((R ^ (3 : ℕ))⁻¹ / Real.sqrt units.hbar) := by
        rw [hSqrt]
        gcongr
      _ = B / R^2 := by
        dsimp only [B]
        field_simp
  have huOrd : Amplitude (toAmp units u) := by rw [toAmp_sub_eq]; exact amplitude_sub (hf t ht) (hw t)
  have hu : Amplitude u := amplitude_sub (smooth_amplitude (hMotion t ht).1)
    (smooth_amplitude (A.lift (A.launch 8 + t)).2.1)
  have hLow : normAmp (lowAmplitude (ρ R) (toAmp units u)) ≤ (C + 2 * B) / R^2 := by
    have hSplit : lowAmplitude (ρ R) (toAmp units u) = lowAmplitude (ρ R) (f t - f 0) +
        lowAmplitude (ρ R) (w 0) + -lowAmplitude (ρ R) (w t) := by
      rw [toAmp_sub_eq]
      funext k
      by_cases hk : ‖k‖ < ρ R <;> simp [lowAmplitude, hk, h0, f, w, sub_eq_add_neg, add_assoc]
    rw [hSplit]
    have hA := lowAmplitude_valid (ρ R) (amplitude_sub (hf t ht) (hf 0 ht₀))
    have hB₀ := lowAmplitude_valid (ρ R) (hw 0)
    have hBt := lowAmplitude_valid (ρ R) (hw t)
    have hNeg : normAmp (-lowAmplitude (ρ R) (w t)) = normAmp (lowAmplitude (ρ R) (w t)) := by
      have h := ampLp_smul (-1 : ℂ) hBt
      simp only [neg_smul, one_smul] at h
      rw [← ampLp_norm (amplitude_neg hBt), h, norm_neg, ampLp_norm hBt]
    have hSum := normAmp_add_le (amplitude_add hA hB₀) (amplitude_neg hBt)
    rw [hNeg] at hSum
    refine (hSum.trans (add_le_add (normAmp_add_le hA hB₀) le_rfl)).trans ?_
    exact (add_le_add (add_le_add hInc' (hRef 0 ht₀)) (hRef t ht)).trans_eq (by ring)
  have hTail : (Real.sqrt (units.hbar * ρ R))⁻¹ * normAmp u ≤ 1 / R^2 := by
    have hS : units.hbar * ρ R = ((R ^ p)⁻¹)^2 := by
      dsimp only [ρ]
      field_simp [units.quantum.ne']
    rw [hS, Real.sqrt_sq hInv.le, inv_inv, ← Dirichlet.xNorm_zero_eq_normAmp]
    refine (mul_le_mul_of_nonneg_left (hAccuracy t ht) (by positivity)).trans_eq ?_
    rw [pow_add R p 2]
    field_simp
  have hSplit := normAmp_toAmp_le_reference_add_low_add_energy hu zero_amplitude huOrd
    (by rw [toAmp_zero]; exact zero_amplitude) hρ
  simp only [sub_zero, toAmp_zero, normAmp_zero, zero_add] at hSplit
  have hOrd : normAmp (toAmp units u) ≤ R⁻¹ := by
    calc
      _ ≤ (C + 2 * B) / R^2 + 1 / R^2 := hSplit.trans (by gcongr)
      _ = (C + 2 * B + 1) / R^2 := by ring
      _ ≤ R⁻¹ := (div_le_iff₀ (sq_pos_of_pos hR₀)).2 (by
        have hb := (le_max_right _ _).trans hR
        rwa [pow_two, ← mul_assoc, inv_mul_cancel₀ hR₀.ne', one_mul])
  refine ⟨hOrd, ?_, ?_⟩
  · rw [← normAmp_scalar_eq_lpNorm huOrd]
    exact (normAmp_scalar_part_le huOrd).trans hOrd
  · have heq : f t = toAmp units u + w t := by rw [toAmp_sub_eq]; exact (sub_add_cancel _ _).symm
    have hSum : normAmp (f t) ≤ normAmp (toAmp units u) + normAmp (w t) := by
      rw [heq]
      exact normAmp_add_le huOrd (hw t)
    linarith only [hSum, hOrd, inv_le_one_of_one_le₀ hR₁]

end QG.Scalar.Fields
