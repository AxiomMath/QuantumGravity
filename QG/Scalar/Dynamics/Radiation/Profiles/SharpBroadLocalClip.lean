import QG.Scalar.Integration.Experiments.RegisteredNewtonRows
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadReference

/-! Dated and reference shell norm bounds at the wider radius ceiling. -/

noncomputable section

open Filter
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

open private idealColourCut_row_price idealColourCut_row_unique
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutNorm
open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

set_option autoImplicit false

private theorem broad_wide_energy {l D : ℝ} (hl : 2 ≤ l) (hD : D ≤ 2*l^(201/200 : ℝ)) :
    D ≤ l^3 := by
  have h₁ : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hl
  calc
    _ ≤ 2*l^(201/200 : ℝ) := hD
    _ ≤ l*l^2 := mul_le_mul hl
      ((Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (201/200 : ℝ) ≤ 2)).trans_eq
        (Real.rpow_natCast l 2)) (by positivity) (by positivity)
    _ = _ := by ring

/-- The operator bound for the actual dated shell uses its scheduled occupation cap.
The energy premise supplies the row representation in the proof. -/
theorem broad_dated_wide {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀} (Y : NewtonRows Z visible Ec δ a) :
    ∀ᶠ l : ℝ in atTop, ∀ {D : ℝ}, 0 ≤ D → D ≤ 2*l^(201/200 : ℝ) →
      ∀ i, r (Z.window.d+i) ≤ l^32 → ‖Z.window.datedShell completedSectors (Y.U D) i‖ ≤ l^100 := by
  let w := Z.window
  obtain ⟨A, hA, hRows⟩ := idealColourCut_row_price cube (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 w completedSectors
  have hLog := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 32)).eventually
    (broad_radius_log_power 121 (η := 1/32) (a := 1) (by norm_num) one_pos)
  filter_upwards [eventually_ge_atTop (max 2 A), hLog] with l hLarge hLog
  intro D hD hDMax i hi
  let s := idealColourCutRadius w i
  let u := wickVertexDyadicStageLength (w.J i)
  have hl₂ := (le_max_left 2 A).trans hLarge
  have hl : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hl₂
  have hl₀ := zero_lt_one.trans_le hl
  have hAl := (le_max_right 2 A).trans hLarge
  have hs : 1 ≤ s := idealColourCut_radius_one w i
  have hsMax : s ≤ l^32 := hi
  have hStage := wickVertexDyadic_stagePrice hs (w.stage i).1 (w.stage i).2
  have hLen : u ≤ 1 + w.J i := by
    have hj₀ : 0 < w.J i := by linarith [(w.stage i).1]
    have hLogJ : 0 ≤ Real.log (w.J i) := Real.log_nonneg (by linarith [(w.stage i).1])
    unfold u wickVertexDyadicStageLength
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log (w.J i) by positivity),
      Real.log_le_sub_one_of_pos hj₀]
  have hLen' : u ≤ 2 + Real.log (1+l^(32 : ℝ)) := by
    have hsMax' : s ≤ l^(32 : ℝ) := by
      rw [show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hsMax
    have hLogMono : Real.log (1+s) ≤ Real.log (1+l^(32 : ℝ)) :=
      Real.log_le_log (by positivity) (add_le_add_right hsMax' 1)
    have hJ : w.J i ≤ 1 + Real.log (1+s) := (w.stage i).2
    linarith only [hLen, hJ, hLogMono]
  have hLenPow : u^121 ≤ l := calc
    _ ≤ (2 + Real.log (1+l^(32 : ℝ)))^121 :=
      pow_le_pow_left₀ (zero_le_one.trans hStage.1) hLen' 121
    _ ≤ (l^(32 : ℝ))^(1/32 : ℝ) := by simpa only [one_mul] using hLog
    _ = _ := by rw [← Real.rpow_mul hl₀.le]; norm_num
  have hCap : (w.cap i : ℝ) ≤ 2*s^2 := calc
    _ = 2 * (occupation s (w.J i) : ℝ) := by
      rw [show w.cap i = 2 * occupation s (w.J i) from Z.scheduled.cap i,
        Nat.cast_mul, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_left hStage.2.2 (by norm_num)
  have hSize : Real.sqrt ((w.cap i : ℝ)+1) ≤ l^33 := calc
    _ ≤ 2*s := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hCap, one_le_pow₀ hs (n := 2)]⟩
    _ ≤ l*l^32 := mul_le_mul hl₂ hsMax (zero_le_one.trans hs) hl₀.le
    _ = _ := by ring
  obtain ⟨V, hV, hPrice, _⟩ := hRows i D hD (w.cap i) (w.F i) (w.bounded i) (w.cutoff i)
  have hRow : V = Y.U D i := idealColourCut_row_unique hV (Y.windows D hD i)
  change ‖idealColourCutShell w completedSectors i (Y.U D i)‖ ≤ _
  rw [← hRow]
  calc
    _ ≤ A*u^121*Real.sqrt ((w.cap i : ℝ)+1)*D := hPrice
    _ ≤ l*l*l^33*l^3 :=
      mul_le_mul (mul_le_mul (mul_le_mul hAl hLenPow
          (pow_nonneg (zero_le_one.trans hStage.1) _) hl₀.le)
        hSize (Real.sqrt_nonneg _) (by positivity)) (broad_wide_energy hl₂ hDMax) hD (by positivity)
    _ = l^38 := by ring
    _ ≤ l^100 := pow_le_pow_right₀ hl (by decide)

/-- The reference norm at the wider radius ceiling follows by rescaling the
parameter of the existing reference estimate. -/
theorem broad_reference_wide {c : Constants} {N : ℕ}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∀ᶠ l : ℝ in atTop, ∀ {D : ℝ} (hD : 0 ≤ D), D ≤ 2*l^(201/200 : ℝ) →
      ∀ i, r (w.d+i) ≤ l^32 → ‖broadReference C w hD i‖ ≤ l^100 := by
  have hClip := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 32)).eventually
    (broad_reference_clip C w)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hClip] with l hl₂ hClip
  intro D hD hDMax i hi
  have hl : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hl₂
  have hl₀ := zero_lt_one.trans_le hl
  have hD' : D ≤ (l^(32 : ℝ))^(11/10 : ℝ) := by
    refine (broad_wide_energy hl₂ hDMax).trans ?_
    rw [← Real.rpow_mul hl₀.le, ← Real.rpow_natCast l 3]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hi' : r (w.d+i) ≤ (l^(32 : ℝ))^(102/100 : ℝ) := by
    refine hi.trans ?_
    rw [← Real.rpow_mul hl₀.le, ← Real.rpow_natCast l 32]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  refine (hClip hD hD' i hi').trans ?_
  rw [← Real.rpow_natCast (l^(32 : ℝ)) 3, ← Real.rpow_mul hl₀.le, ← Real.rpow_natCast l 100]
  exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)

end QG.Scalar.Dynamics.Radiation
