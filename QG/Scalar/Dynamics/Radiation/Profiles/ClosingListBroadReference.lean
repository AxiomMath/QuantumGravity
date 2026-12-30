import QG.Scalar.Dynamics.Radiation.Profiles.BroadReference

/-! A growing-window operator bound for the uncut reference shell. -/

noncomputable section

open Filter
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Integration.RegisteredSplitting

namespace QG.Scalar.Dynamics.Radiation

open private idealColourCut_row_price idealColourCut_row_unique
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutNorm
open private broad_near_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadNear

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The uncut reference has cubic operator norm at the broad energy and radius ceilings. -/
theorem broad_reference_clip {c : Constants} {N : ℕ}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∀ᶠ l : ℝ in atTop, ∀ {D : ℝ} (hD : 0 ≤ D), D ≤ l^(11/10 : ℝ) →
      ∀ i, r (w.d+i) ≤ l^(102/100 : ℝ) → ‖broadReference C w hD i‖ ≤ l^3 := by
  obtain ⟨A, hA, hRows⟩ := idealColourCut_row_price C (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 w completedSectors
  let K := 24/c.hbar
  have hK : 0 ≤ K := div_nonneg (by norm_num) c.quantum.le
  filter_upwards [eventually_ge_atTop (1 : ℝ), broad_near_log_power 121 one_pos,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 38/100)).eventually_ge_atTop (K+2),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).eventually_ge_atTop A]
    with l hl hLog hAbsorb hAAbsorb
  intro D hD hDMax i hi
  let s := idealColourCutRadius w i
  let u := wickVertexDyadicStageLength (w.J i)
  let e := idealColourCutEdge w i
  let m := idealColourCutReferenceCap w D i
  let x := l^(222/100 : ℝ)
  have hl₀ := zero_lt_one.trans_le hl
  have hs : 1 ≤ s := idealColourCut_radius_one w i
  have hs₀ := zero_lt_one.trans_le hs
  have hsMax : s ≤ l^(102/100 : ℝ) := hi
  have hu : 1 ≤ u := (idealColourCut_stage w i).1
  have hu₀ := zero_lt_one.trans_le hu
  have he : 0 < e := idealColourCut_edge_pos w i
  have hx : 1 ≤ x := by
    dsimp only [x]
    exact Real.one_le_rpow hl (by norm_num)
  have huJ : u ≤ 1 + w.J i := by
    have hj₀ : 0 < w.J i := by linarith [(w.stage i).1]
    have hLogJ : 0 ≤ Real.log (w.J i) := Real.log_nonneg (by linarith [(w.stage i).1])
    unfold u wickVertexDyadicStageLength
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log (w.J i) by positivity),
      Real.log_le_sub_one_of_pos hj₀]
  have hRadiusSq : l^(102/100 : ℝ) ≤ l^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have huLog : u ≤ 2 + Real.log (1+l^2) := by
    have hLogMono := Real.log_le_log (show 0 < 1+s by positivity)
      (add_le_add le_rfl (hsMax.trans hRadiusSq))
    have hjMax : w.J i ≤ 1 + Real.log (1+s) := (w.stage i).2
    linarith only [huJ, hjMax, hLogMono]
  have huPow : u^121 ≤ l^(1/10 : ℝ) :=
    ((pow_le_pow_left₀ hu₀.le huLog 121).trans (by simpa only [one_mul] using hLog)).trans
      (Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (1/100 : ℝ) ≤ 1/10))
  have huMax : u ≤ l^(1/10 : ℝ) := (le_self_pow₀ hu (by decide : 121 ≠ 0)).trans huPow
  have hRatio : D/e ≤ K*x := calc
    _ = K*(D*s*u) := by
      change D/(c.hbar/(24*s*u)) = (24/c.hbar)*(D*s*u)
      rw [div_div_eq_mul_div]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ K*(l^(11/10 : ℝ)*l^(102/100 : ℝ)*l^(1/10 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul hDMax hsMax hs₀.le (by positivity)) huMax hu₀.le (by positivity))
        hK
    _ = _ := by dsimp only [x]; rw [← Real.rpow_add hl₀, ← Real.rpow_add hl₀]; norm_num
  have hCeil : (⌈D/e⌉₊ : ℝ) ≤ K*x+1 :=
    (Nat.ceil_lt_add_one (div_nonneg hD he.le)).le.trans (add_le_add hRatio le_rfl)
  have hCount : (idealColourCutCount w i : ℝ) ≤ x := calc
    _ ≤ s^2 := (wickVertexDyadic_stagePrice hs (w.stage i).1 (w.stage i).2).2.2
    _ ≤ (l^(102/100 : ℝ))^2 := pow_le_pow_left₀ hs₀.le hsMax 2
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hl₀.le]
      exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hCap : (m : ℝ)+1 ≤ l^(26/10 : ℝ) := calc
    _ ≤ (K+1)*x+1 := by
      rw [show m = max ⌈D/e⌉₊ (idealColourCutCount w i) from rfl, Nat.cast_max]
      have hMax : max (⌈D/e⌉₊ : ℝ) (idealColourCutCount w i : ℝ) ≤ (K+1)*x :=
        max_le (hCeil.trans (by linarith only [hx]))
          (hCount.trans (le_mul_of_one_le_left (zero_le_one.trans hx) (by linarith only [hK])))
      exact add_le_add hMax le_rfl
    _ ≤ (K+2)*x := by linarith only [hx]
    _ ≤ l^(38/100 : ℝ)*x := mul_le_mul_of_nonneg_right hAbsorb (zero_le_one.trans hx)
    _ = _ := by dsimp only [x]; rw [← Real.rpow_add hl₀]; norm_num
  have hSize : Real.sqrt ((m : ℝ)+1) ≤ l^(13/10 : ℝ) := calc
    _ ≤ Real.sqrt (l^(26/10 : ℝ)) := Real.sqrt_le_sqrt hCap
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl₀.le]; norm_num
  obtain ⟨V, hV, hPrice, _⟩ := hRows i D hD m (idealColourCutReferenceProfile w D i)
    (idealColourCut_reference_bounded w D i) (idealColourCut_reference_cutoff w D i)
  calc
    _ ≤ A*u^121*Real.sqrt ((m : ℝ)+1)*D := by
      unfold broadReference
      rw [← idealColourCut_row_unique hV (broad_reference_row C w hD i)]
      exact hPrice
    _ ≤ l^(1/2 : ℝ)*l^(1/10 : ℝ)*l^(13/10 : ℝ)*l^(11/10 : ℝ) :=
      mul_le_mul (mul_le_mul (mul_le_mul hAAbsorb huPow (by positivity) (by positivity))
        hSize (by positivity) (by positivity)) hDMax hD (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hl₀, ← Real.rpow_add hl₀, ← Real.rpow_add hl₀, ← Real.rpow_natCast]
      norm_num

end QG.Scalar.Dynamics.Radiation
