import QG.Scalar.Dynamics.Radiation.Shifts.LargeShiftLow

/-! Exclusion of the shift low test on the original retained filling rows. -/

noncomputable section

open Filter Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields
open QG.Scalar.Dynamics.Radiation

namespace QG.Scalar.Integration.RegisteredShift

open private centralBand filling from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells
open private frequency_nonneg from QG.Scalar.Fields.Occupation.Rounding
open private impulseHardLegs_mem from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHard

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4096

/-- The original central-band filling test and the unit TT bound exclude
every low face for large ordinary scales, uniformly over the patch. -/
theorem body_miss (c : Constants) {C K : ℝ} (hC : 1 ≤ C) (hK : 100 ≤ K)
    {w : ℝ → ℝ} (hw : subpower atTop id w 0) :
    ∀ᶠ d : ℝ in atTop, ∀ (patch : SpinShellObservable (ResponseRetainedRow → Prop))
      {n : ℕ} {k : Shell n} {σ : Spins n},
      Body.energy c k ∈ Icc (d/C) (C*d) →
      filling C d (responseBandSums c (centralBand C d) k) →
      (∀ i, σ i ≠ sc → frequency c (k i) ≤ 1) →
      ¬ ShiftLowTest c K w patch n k σ := by
  let θ : ℝ := 1/20000
  have hθ : 0 < θ := by norm_num [θ]
  have hθ' : θ < 1/10000 := by norm_num [θ]
  have hGap : (0 : ℝ) < θ/10 := by positivity
  have hCpos := zero_lt_one.trans_le hC
  have hKpos : 0 < K := by linarith only [hK]
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (C*K),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/500)).eventually_ge_atTop K,
    (tendsto_rpow_atTop (half_pos hθ)).eventually_ge_atTop K,
    shifted_filling_guard_bounds c hC hGap hθ hθ',
    shifted_filling_guard_exclusions c hC le_rfl hGap hθ hθ' (one_div_pos.mpr hKpos) hw]
    with d hd hFloor hGuard hLeg hBounds hExclusions
  simp only [sub_zero, add_zero, Real.rpow_one] at hBounds hExclusions
  intro patch n k σ hEnergy hFilling hTT
  let E := Body.energy c k
  have hE : K < E :=
    ((lt_div_iff₀ hCpos).mpr (by simpa only [mul_comm] using hFloor)).trans_le hEnergy.1
  have hE₀ : 0 ≤ E := (hKpos.trans hE).le
  have hBand : centralBand C d ⊆
      Icc (d ^ (-(247/1000 : ℝ)) / C) (C * d ^ (-(143/1000 : ℝ))) := by
    unfold centralBand
    exact Icc_subset_Icc
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hd (by norm_num)) hCpos.le)
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hd (by norm_num)) hCpos.le)
  have hOutside : (responseBandSums c (centralBand C d) k).1 ≤ C * d ^ (1-θ) :=
    hFilling.1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd (by norm_num [θ])) hCpos.le)
  obtain ⟨hLower, _, hSmall⟩ := hBounds k hBand hEnergy.1 hEnergy.2 hOutside
  have hWidth := (hExclusions k hBand hEnergy.1 hEnergy.2 hOutside).2.1
  have hPrincipal : K * E ^ (3/4 : ℝ) < Guard.B c k := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hGuard (Real.rpow_nonneg hE₀ _)).trans_lt hLower
  have hFrequency (i : Fin n) : frequency c (k i) ≤ E/4 :=
    (le_mul_of_one_le_left (frequency_nonneg c (k i))
      ((by linarith only [hK] : 1 ≤ K).trans hLeg)).trans (hSmall i)
  have hCut (i : Fin n) : frequency c (k i) ≤ E/K := by
    apply (le_div_iff₀ hKpos).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hLeg (frequency_nonneg c (k i))).trans
      ((hSmall i).trans (by linarith only [hE₀]))
  have hNone : impulseHardLegs c (E/K) k = ∅ := by
    ext i
    simp [impulseHardLegs_mem, not_lt_of_ge (hCut i)]
  simp only [ShiftLowTest, not_or]
  refine ⟨hE.not_ge, hPrincipal.not_ge, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hW, hB, _⟩
    exact (hWidth hW).not_ge hB
  · rintro ⟨i, hi⟩
    exact (hFrequency i).not_gt hi
  · change ¬ 8 ≤ (impulseHardLegs c (E/K) k).card
    simp [hNone]
  · rintro ⟨⟨i, hi⟩, _⟩
    exact (hCut i).not_gt hi
  · rintro ⟨i, hiTT, hiHigh, _⟩
    have hPower : 1 ≤ E ^ (4/5 : ℝ) :=
      Real.one_le_rpow (by linarith only [hK, hE]) (by norm_num)
    exact ((hTT i hiTT).trans hPower).not_gt hiHigh

end QG.Scalar.Integration.RegisteredShift
