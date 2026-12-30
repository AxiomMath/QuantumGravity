import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadLowCenter
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileRight

/-! Shell prices at a polynomially enlarged dilation. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering
open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ}

private theorem broad_precision_rpow {l : ℝ} (hl : 0 ≤ l) {k : ℕ} (hk : k ≠ 0) (ε : ℝ) :
    (l^k)^(ε/(k:ℝ)) = l^ε := by
  rw [← Real.rpow_natCast l k, ← Real.rpow_mul hl, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk)]

/-- The stage length of any shell through the enlarged ceiling is subpower at the incident scale. -/
theorem broad_precision_stage {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (w : SplittingWindows N c)
    {k : ℕ} (hk : 1 ≤ k) {i : ℕ → ℕ} (hi : ∀ᶠ n in atTop, r (w.d+i n) ≤ (L n^k)^32) :
    subpower atTop L (fun n => wickVertexDyadicStageLength (w.J (i n))) 0 := by
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast hk
  have hk' : k ≠ 0 := by omega
  have hRadius : Tendsto (fun n => (L n^k)^32) atTop atTop :=
    (tendsto_pow_atTop (by decide : (32:ℕ) ≠ 0)).comp ((tendsto_pow_atTop hk').comp hL)
  intro ε hε
  have hη : 0 < ε/(k:ℝ)/32 := div_pos (div_pos hε hk₀) (by norm_num)
  filter_upwards [hL.eventually_ge_atTop (1:ℝ), hi,
    hRadius.eventually (broad_radius_log_power 1 (a := 1) hη one_pos)] with n hl hsMax hLog
  let s := r (w.d+i n)
  let j := w.J (i n)
  have hs : 1 ≤ s := idealColourCut_radius_one w (i n)
  have hj : 3 ≤ j := (w.stage (i n)).1
  have hjMax : j ≤ 1+Real.log (1+s) := (w.stage (i n)).2
  have hLen : wickVertexDyadicStageLength j ≤ 1+j := by
    have hj₀ : 0 < j := by linarith only [hj]
    have hjLog : 0 ≤ Real.log j := Real.log_nonneg (by linarith only [hj])
    unfold wickVertexDyadicStageLength
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+Real.log j by linarith only [hjLog]),
      Real.log_le_sub_one_of_pos hj₀]
  have hMono := Real.log_le_log (show 0 < 1+s by linarith only [hs]) (add_le_add_right hsMax 1)
  rw [zero_add, abs_of_nonneg (zero_le_one.trans (idealColourCut_stage w (i n)).1)]
  calc
    _ ≤ 1+j := hLen
    _ ≤ 2+Real.log (1+(L n^k)^32) := by linarith only [hjMax, hMono]
    _ ≤ ((L n^k)^32)^(ε/(k:ℝ)/32) := by simpa only [Function.comp_apply, pow_one, one_mul] using hLog
    _ = (L n^k)^(ε/(k:ℝ)) := by
      rw [← Real.rpow_natCast (L n^k) 32, ← Real.rpow_mul (pow_nonneg (zero_le_one.trans hl) _),
        Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (32:ℝ) ≠ 0)]
    _ = (L n)^ε := broad_precision_rpow (zero_le_one.trans hl) hk' ε

/-- The cardinality of every retained shell set through the enlarged ceiling is subpower. -/
theorem broad_precision_card {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (d : ℕ)
    {k : ℕ} (hk : 1 ≤ k) {I : ℕ → Finset ℕ}
    (hI : ∀ᶠ n in atTop, ∀ i ∈ I n, r (d+i) ≤ (L n^k)^32) :
    subpower atTop L (fun n => ((I n).card:ℝ)) 0 := by
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast hk
  have hk' : k ≠ 0 := by omega
  have hPow : Tendsto (fun n => L n^k) atTop atTop := (tendsto_pow_atTop hk').comp hL
  intro ε hε
  filter_upwards [hL.eventually_ge_atTop (1:ℝ), hI,
    hPow.eventually (newton_profile_cardinality (div_pos hε hk₀))] with n hl hn hCard
  rw [zero_add, abs_of_nonneg (Nat.cast_nonneg _)]
  exact (hCard d (I n) hn).trans_eq (broad_precision_rpow (zero_le_one.trans hl) hk' ε)

/-- The inverse-half weighted incident label supplies the extreme-shell centre bound. -/
theorem broad_precision_low (w : SplittingWindows N c) {l : ℝ} (hl : 0 < l) {f : Amp}
    (hf : Amplitude f)
    (hw : let g := weightAmp (fun k => ‖k‖^(-(1/2):ℝ)) f
          Amplitude g ∧ Real.sqrt 6 * normAmp g ≤ Real.sqrt l) (i : ℕ) :
    normAmp (idealColourLocalCenter w i (dilate l (l • f))) ≤ l^2/Real.sqrt (idealColourCutRadius w i) := by
  let g := weightAmp (fun k => ‖k‖^(-(1/2):ℝ)) f
  let s := idealColourCutRadius w i
  calc
    _ ≤ l*Real.sqrt (6*l/s)*normAmp g := broad_center_low w i hl hf hw.1
    _ = (l*Real.sqrt l/Real.sqrt s)*(Real.sqrt 6*normAmp g) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 6)]
      ring
    _ ≤ (l*Real.sqrt l/Real.sqrt s)*Real.sqrt l := mul_le_mul_of_nonneg_left hw.2 (by positivity)
    _ = l*(Real.sqrt l)^2/Real.sqrt s := by ring
    _ = _ := by rw [Real.sq_sqrt hl.le, pow_two]

end QG.Scalar.Dynamics.Radiation
