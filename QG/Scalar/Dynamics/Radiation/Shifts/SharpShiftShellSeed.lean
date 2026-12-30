import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellFree
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHardRetained
import QG.Scalar.Fields.Probes.Moments.ResponseRetainedReturnSum

/-! Entry shell supports on the actual retained row projections. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open private centralBand rest_eq hardEnergy from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells
open private retained_row_energy_le from QG.Scalar.Fields.Probes.Moments.ResponseRetainedReturnSum
open private responseBand_outside_nonneg from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftExclusion
open private frequency_nonneg from QG.Scalar.Fields.Occupation.Rounding
open private outside_mono from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuterColumns

theorem sharp_shift_shell_seed (c : Constants) {C θ : ℝ}
    (hC : 1 ≤ C) (hθ : 0 < θ) (hθ' : θ < 1/10000) :
    ∃ C' ≥ C, ∃ d₀ ≥ (1 : ℝ), ∀ (R₀ : ℝ)
      (patch : SpinShellObservable (ResponseRetainedRow → Prop)) (top : ℝ)
      (order : ResponseRetainedRow ≃ ℕ) (v : completedHilbert.E) (i : ResponseRetainedRow),
      let d : ℝ := 2^i.2.2
      d₀ ≤ d →
        ShiftOuterFilling c C' C' d 0 θ (49/200) (29/200)
          (responseRetainedFillingVector (x := base c) completedSectors C R₀ patch top order v i) ∧
        ShiftOuterHard c C' C d θ
          (responseRetainedHardVector (x := base c) completedSectors C R₀ patch top order v i) := by
  have hCp : 0 < C := zero_lt_one.trans_le hC
  let D := max (2*C) (2+(16*C+1)*C)
  have hCD : C ≤ D := (show C ≤ 2*C by linarith).trans (le_max_left ..)
  have hDp : 0 < D := hCp.trans_le hCD
  have hAbsPower : 0 < 1-θ-(79/100 : ℝ) := by linarith
  have hThreshold := impulseHardThreshold_eventually c (r := 1) (R := 1) (p := 1/2) (q := 1/2)
    hCp zero_lt_one zero_le_one (by norm_num) (by norm_num)
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hThreshold.and
    (((tendsto_rpow_atTop hAbsPower).eventually_ge_atTop C).and
      ((tendsto_rpow_atTop (by norm_num : 0 < (3/5 : ℝ))).eventually_ge_atTop
        (C * Real.exp 1))))
  refine ⟨D, hCD, max 1 a, le_max_left .., ?_⟩
  intro R₀ patch top order v i d hd
  have hd₁ : 1 ≤ d := (le_max_left ..).trans hd
  have hdp : 0 < d := zero_lt_one.trans_le hd₁
  obtain ⟨⟨_, hTLow, hTHigh, _, _, _⟩, hAbs, hExp⟩ := ha d ((le_max_right ..).trans hd)
  have hCap : C*d^(79/100 : ℝ) ≤ d^(1-θ) := by
    calc
      _ ≤ d^(1-θ-(79/100 : ℝ))*d^(79/100 : ℝ) :=
        mul_le_mul_of_nonneg_right hAbs (Real.rpow_nonneg hdp.le _)
      _ = _ := by rw [← Real.rpow_add hdp, sub_add_cancel]
  have hFock : (base c).F = completedSectors.fock c.hbar := rfl
  have hPart := responseRetained_band_partition (x := base c) completedSectors hFock C R₀ patch top order v i
  constructor
  · intro n
    filter_upwards [hPart.2.1 n] with k hk σ hσ
    obtain ⟨hTest, hFill, _⟩ := hk σ hσ
    change (responseBandSums c (centralBand C d) k).1 ≤ C*d^(79/100 : ℝ) at hFill
    have hBand : centralBand C d ⊆ Icc (d^(-(49/200 : ℝ))/D) (D*d^(-(29/200 : ℝ))) := by
      unfold centralBand
      rw [← neg_div, ← neg_div]
      exact Icc_subset_Icc (div_le_div_of_nonneg_left (Real.rpow_nonneg hdp.le _) hCp hCD)
        (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hdp.le _))
    refine ⟨?_, (outside_mono c hBand k).trans (hFill.trans hCap)⟩
    simp only [sub_zero, add_zero, Real.rpow_one]
    have hLowerC : d/D ≤ d/C := div_le_div_of_nonneg_left hdp.le hCp hCD
    by_cases hi : i.1 = 2
    · let R := r i.2.1
      have hTest' := hTest
      simp only [responseRetainedTest, hi, ite_true] at hTest'
      obtain ⟨_, _, hRlow, hRhigh, _, hRest, _, _⟩ := hTest'
      have hRexp : Real.exp 1 ≤ R := by
        apply le_of_mul_le_mul_left _ hCp
        simpa only [mul_comm (Real.exp 1) C] using hExp.trans hRlow
      have hR₁ : 1 ≤ R := (Real.one_le_exp zero_le_one).trans hRexp
      have hLog : 1 ≤ Real.log R := (Real.le_log_iff_exp_le (zero_lt_one.trans_le hR₁)).mpr hRexp
      have hSqrt : 1 ≤ Real.sqrt (Real.log R) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hLog
      have hRestLo : d ≤ responseRestEnergy c R k σ := hRest.1
      rw [rest_eq] at hRestLo
      have hCarrier : 0 ≤ IdleLaw.carrierE c R k σ :=
        Finset.sum_nonneg (fun j _ => frequency_nonneg c (k j))
      have hRpow : R^(56/100 : ℝ) ≤ R := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num : (56/100 : ℝ) ≤ 1)
      have hRdiv : R/Real.sqrt (Real.log R) ≤ R := by
        simpa only [div_one] using
          div_le_div_of_nonneg_left (zero_le_one.trans hR₁) zero_lt_one hSqrt
      have hRcap : R ≤ C*d := hRhigh.trans (mul_le_mul_of_nonneg_left
        (by simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hd₁ (by norm_num : (2/3 : ℝ) ≤ 1)) hCp.le)
      have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
      have hE := retained_row_energy_le C R₀ patch i k σ hTest
      rw [shell_impulse_physical_energy, responseRetainedRowCeiling] at hE
      simp only [hi, ite_true] at hE
      change c.mass * Body.energy c k ≤
        max 0 (c.mass * (2*d + 16*(C*(R/Real.sqrt (Real.log R))) + R^(56/100 : ℝ))) at hE
      rw [max_eq_right (by positivity)] at hE
      have hTotal := le_of_mul_le_mul_left hE hMass
      refine ⟨(div_le_self hdp.le (hC.trans hCD)).trans (by linarith), ?_⟩
      calc
        Body.energy c k ≤ 2*d + 16*(C*(R/Real.sqrt (Real.log R))) + R^(56/100 : ℝ) := hTotal
        _ ≤ 2*d + 16*(C*R) + R := by gcongr
        _ ≤ 2*d + 16*(C*(C*d)) + C*d := by gcongr
        _ = (2+(16*C+1)*C)*d := by ring
        _ ≤ D*d := mul_le_mul_of_nonneg_right (le_max_right ..) hdp.le
    · simp only [responseRetainedTest, hi, ite_false] at hTest
      obtain ⟨_, _, _, hE, _, _⟩ := hTest
      exact ⟨hLowerC.trans hE.1, hE.2.trans (mul_le_mul_of_nonneg_right hCD hdp.le)⟩
  · intro n
    have hHard := responseRetained_hard_group (x := base c) completedSectors hFock C R₀ patch top order
      v i hTLow hTHigh
    filter_upwards [hHard n, hPart.2.2 n] with k hHard hRow σ hσ
    obtain ⟨hGroup, hOut, _⟩ := hHard σ hσ
    obtain ⟨hTest, hOld, _, _⟩ := hRow σ hσ
    simp only [responseRetainedTest, hOld, ite_false] at hTest
    obtain ⟨_, _, _, hE, _, _⟩ := hTest
    change d/C ≤ Body.energy c k ∧ Body.energy c k ≤ C*d at hE
    change (responseBandSums c (Ioi (impulseHardThreshold C d)) k).1 ≤ C*d^(2/5 : ℝ) at hOut
    have hDecomp := impulseHardGroup_outsideSum c (impulseHardThreshold C d) k
    have hNonneg := responseBand_outside_nonneg c (I := Ioi (impulseHardThreshold C d)) k
    have hHalf : C*d^(2/5 : ℝ) ≤ d/(2*C) := by
      have hT : impulseHardThreshold C d ≤ d/(2*C) :=
        div_le_div_of_nonneg_left hdp.le (by positivity) (by linarith [hCp])
      exact hTLow.trans hT
    have hLower : d/D ≤ d/(2*C) :=
      div_le_div_of_nonneg_left hdp.le (by positivity) (le_max_left ..)
    have hEq : d/C = 2 * (d/(2*C)) := by field_simp
    have hUpper : C*d ≤ D*d := mul_le_mul_of_nonneg_right hCD hdp.le
    exact ⟨hGroup, ⟨by linarith [hE.1, hOut, hDecomp, hHalf, hLower, hEq],
      by linarith [hE.2, hNonneg, hDecomp, hUpper]⟩,
      hOut.trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hd₁ (by norm_num : (2/5 : ℝ) ≤ 79/100)) hCp.le).trans hCap)⟩

end QG.Scalar.Dynamics.Radiation
