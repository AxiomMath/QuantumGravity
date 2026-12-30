import QG.Scalar.Dynamics.Einstein.Opening.OpeningLoadBounds
import QG.Scalar.Dynamics.Einstein.Opening.OpeningProfileDirection
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadSoftPlateau
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareLog

/-! Load estimates for varying incident norm and the shared logarithmic profile. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private middle_center from QG.Scalar.Dynamics.Einstein.Rotations.MiddlePolar
open private broad_profile_weighted_square from QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadSoftPlateau

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {N : ℕ} (w : SplittingWindows N c)

/-- The geometric load is linear in the bound on the second weighted norm. -/
theorem broad_share_load_geometric {L : ℝ} (hL : 0 < L) (i : ℕ) {f : Amp}
    (hf : Amplitude f) (hf₂ : Amplitude (weightAmp (labelWeight 2) f))
    {H : ℝ} (hH : 0 ≤ H) (h₂ : normAmp (weightAmp (labelWeight 2) f) ≤ H) :
    let R := idealColourCutRadius w i
    let u := wickVertexDyadicStageLength (w.J i)
    openingLoad w i L f ≤ (144*u)^2 * min (L/R) (R/L) * H := by
  intro R u
  let d := normAmp (idealColourLocalCenter w i (dilate L (L • f)))
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hu : 1 ≤ u := (idealColourCut_stage w i).1
  have hR : 0 < R := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hOne : 1 ≤ (144*u)^2 := one_le_pow₀ (by linarith)
  have hSmall : d ≤ L*H := ((opening_local_center w i hL hf).2).trans
    (mul_le_mul_of_nonneg_left ((bare_norm_le_weighted hf 2 hf₂).trans h₂) hL.le)
  have hHigh : (L/R)^2*d ≤ L*(144*u)^2*H := calc
    _ ≤ (1+6*L/R)^2*d := by
      have he : L/R ≤ 1+6*L/R := by rw [mul_div_assoc]; linarith [div_pos hL hR]
      gcongr
    _ ≤ _ := (middle_center w i 2 hL hf hf₂).1.trans
      (mul_le_mul_of_nonneg_left h₂ (by positivity))
  change d / R ≤ _
  rw [mul_min_of_nonneg _ _ (sq_nonneg _), min_mul_of_nonneg _ _ hH]
  refine le_min ?_ ?_
  · calc
      _ ≤ (L*H)/R := div_le_div_of_nonneg_right hSmall hR.le
      _ = (L/R)*H := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (div_nonneg hL.le hR.le) hOne) hH
  · calc
      _ = ((L/R)^2*d) * (R/L^2) := by field_simp
      _ ≤ L*(144*u)^2*H * (R/L^2) := mul_le_mul_of_nonneg_right hHigh (by positivity)
      _ = _ := by field_simp

/-- A logarithmic profile comparison multiplied by the shell load retains
the inverse logarithm of the scheduled stage. -/
theorem broad_share_load_profile {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ} (_hL : 1 ≤ L) (j i : ℕ),
      c.length * (6 / idealColourCutRadius w i) ≤ (Real.sqrt (r j))⁻¹ →
      ∀ {f : Amp} (_hf : Amplitude f) (_hf₂ : Amplitude (weightAmp (labelWeight 2) f))
        {b n : ℝ}, 0 < b → 2 ≤ n → n ≤ 2*w.J i → w.J i ≤ 2*n →
        normAmp (weightAmp (labelWeight 2) f) ≤ K*b →
        (w.J i)^(1/64 : ℝ) *
          newtonProfileCentre c L (r j) ((w.J i)^32 / idealColourCutRadius w i) f ≤ δ^2/4 →
        let k := newtonColourLogFactor δ a n (b^2)
        |(openingProfile w δ a j L f i)^2 - k^2| * openingLoad w i L f ≤
          C * wickVertexDyadicStageLength (w.J i) * b / Real.log (w.J i) := by
  obtain ⟨D, hD, share⟩ := broad_share_log hδ ha
  let A := 24 / min c.length 1
  have hLength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hA : 0 ≤ A := div_nonneg (by norm_num) (le_min hLength.le zero_le_one)
  refine ⟨D*A*(1+c.length^2*K^2), by positivity, ?_⟩
  intro L hL j i hMeeting f hf hf₂ b n hb hn hStageUpper hStageLower hNorm hFlat k
  let R := idealColourCutRadius w i
  let J := w.J i
  let u := wickVertexDyadicStageLength J
  let q := newtonProfileCentre c L (r j) (1/R) f
  let z := newtonProfileCentre c L (r j) (J^32/R) f
  let P := newtonColourCut δ a J q z
  have hL₀ := zero_lt_one.trans_le hL
  have hJ : 2 ≤ J := (by norm_num : (2 : ℝ) ≤ 3).trans (w.stage i).1
  have hLog : 0 < Real.log J := Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans_le hJ)
  have hu : 0 ≤ u := zero_le_one.trans (idealColourCut_stage w i).1
  have hq : 0 ≤ q ∧ q ≤ c.length^2 * normAmp (weightAmp (labelWeight 2) f)^2 :=
    broad_profile_weighted_square c L (r j) (1/R) hf hf₂
  have hz : 0 ≤ z := (broad_profile_weighted_square c L (r j) (J^32/R) hf hf₂).1
  have hLoad : openingLoad w i L f ≤ (A*u) * Real.sqrt q := by
    apply (sq_le_sq₀ (openingLoad_nonneg ..)
      (mul_nonneg (mul_nonneg hA hu) (Real.sqrt_nonneg q))).mp
    rw [mul_pow, Real.sq_sqrt hq.1]
    exact opening_local_charge w i hL₀ hMeeting hf
  have hqBound : q ≤ c.length^2 * (K*b)^2 := hq.2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2) (sq_nonneg _))
  have hRatio : q/b ≤ c.length^2*K^2*b := (div_le_iff₀ hb).mpr
    (hqBound.trans_eq (by ring))
  have hSum : b + q/b ≤ (1+c.length^2*K^2)*b := calc
    _ ≤ b + c.length^2*K^2*b := add_le_add le_rfl hRatio
    _ = _ := by ring
  have hShare : |P^2-k^2| * Real.sqrt q ≤ (D/Real.log J) * (b+q/b) :=
    share hJ hn hStageUpper hStageLower hq.1 hb hz hFlat
  have hProfile : openingProfile w δ a j L f i = P :=
    (newtonColourCut_factor δ a J q z).symm
  rw [hProfile]
  calc
    _ ≤ |P^2-k^2| * ((A*u) * Real.sqrt q) := mul_le_mul_of_nonneg_left hLoad (abs_nonneg _)
    _ = (A*u) * (|P^2-k^2| * Real.sqrt q) := by ring
    _ ≤ (A*u) * ((D/Real.log J) * (b+q/b)) :=
      mul_le_mul_of_nonneg_left hShare (mul_nonneg hA hu)
    _ ≤ (A*u) * ((D/Real.log J) * ((1+c.length^2*K^2)*b)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hSum (div_nonneg hD hLog.le)) (mul_nonneg hA hu)
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
