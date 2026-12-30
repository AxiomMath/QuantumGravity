import QG.Scalar.BlackHoles.Microscopic.Emission.MainPrefixScore

/-! Block length `⌊M^(4/5)⌋` and window `M^(1/10)` in Volume V, “A narrow tie” (`sp:V:narrow`). -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Evaporation.TerminalWalkScore
open scoped Classical ENNReal NNReal

namespace QG.Scalar.Microscopic.MainPrefix

open MainMassFlight MainMassReference MainWordBlock MainGeometricSmallWindow

/-- Uniform bounds for all three last-block errors and the main-range
reserve at block length `⌊M^(4/5)⌋` and score window `M^(1/10)`. -/
theorem eventually_lastBlockScale (A B H C rateMax slope atom error : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H) (hC : 0 ≤ C) (hRate : 0 ≤ rateMax)
    (hSlope : 0 < slope) (hAtom : 0 ≤ atom) (hError : 0 < error) :
    ∃ K > (0 : ℝ), ∀ᶠ M : ℝ in atTop,
      let n := ⌊M ^ (4 / 5 : ℝ)⌋₊
      let L := (Real.log M) ^ 2
      let δ := (n : ℝ) * (2 * A + B * n) * (L ^ 2 / M ^ 2)
      0 < n ∧ (n : ℝ) * (H * C * (L / M^2)) ≤ error ∧
      ∀ rate ≤ rateMax,
        let W := (2 * M ^ (1 / 10 : ℝ) + 10) + δ +
          rate * ((n : ℝ) * (H * C * L / M)) ^ 2 + Real.log 2
        (2 * W / slope + 1) * (atom / Real.sqrt (n : ℝ)) + (Real.exp δ - 1) +
          (n : ℝ) * (11 * Real.exp (-4 * L)) + M ^ (-1 : ℝ) ≤ K * M ^ (-3 / 10 : ℝ) := by
  let D := 2 * A + B
  let P := H * C
  let U := 12 + D + rateMax * P^2 + Real.log 2
  let K := (2 * U / slope + 1) * (atom * Real.sqrt 2) + 2 * D + 12
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hP : 0 ≤ P := mul_nonneg hH hC
  have hU : 0 ≤ U := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    dsimp [U]
    positivity
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  have hsmall := (isLittleO_log_rpow_rpow_atTop 4
    (show (0 : ℝ) < 1 / 10 by norm_num)).tendsto_div_nhds_zero
  have hdecay (c e : ℝ) (he : 0 < e) :
      ∀ᶠ M : ℝ in atTop, c * M ^ (-e) ≤ error := by
    have ht := (tendsto_rpow_neg_atTop he).const_mul c
    rw [mul_zero] at ht
    exact ht.eventually (eventually_le_nhds hError)
  have hδsmall : ∀ᶠ M : ℝ in atTop, D * M ^ (-3 / 10 : ℝ) ≤ 1 := by
    have h₀ := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 10 by norm_num)).const_mul D
    rw [mul_zero] at h₀
    simpa only [neg_div] using h₀.eventually (eventually_le_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop (show (0 : ℝ) < 4 / 5 by norm_num)).eventually (eventually_ge_atTop (2 : ℝ)),
    hsmall.eventually (eventually_lt_nhds zero_lt_one), hδsmall, hdecay P (11 / 10) (by norm_num)]
    with M hM hlog ht hsmall hδsmall hreserve
  let n := ⌊M ^ (4 / 5 : ℝ)⌋₊
  let L := (Real.log M) ^ 2
  let t := M ^ (4 / 5 : ℝ)
  let q := M ^ (1 / 10 : ℝ)
  let u := M ^ (-3 / 10 : ℝ)
  let δ := (n : ℝ) * (2 * A + B * n) * (L ^ 2 / M ^ 2)
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have ht₀ : 0 < t := Real.rpow_pos_of_pos hM₀ _
  have hq : 1 ≤ q := Real.one_le_rpow hM (by norm_num)
  have hu : 0 ≤ u := Real.rpow_nonneg hM₀.le _
  have hu₁ : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num)
  have hnCast : (n : ℝ) ≤ t := Nat.floor_le ht₀.le
  have hnLow : t / 2 ≤ (n : ℝ) := by
    have h := Nat.lt_floor_add_one t
    change t < (n : ℝ) + 1 at h
    linarith only [h, ht]
  have hnReal : 0 < (n : ℝ) := (half_pos ht₀).trans_le hnLow
  have hn := Nat.cast_pos.mp hnReal
  have hL₁ : 1 ≤ L := one_le_pow₀ hlog
  have hL₀ : 0 ≤ L := zero_le_one.trans hL₁
  have hLsq : L ^ 2 ≤ q := by
    have h := ((div_lt_iff₀ (Real.rpow_pos_of_pos hM₀ (1 / 10))).mp hsmall).le
    rw [one_mul, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by decide, pow_mul] at h
    exact h
  have hL : L ≤ q := (le_self_pow₀ hL₁ (by decide)).trans hLsq
  have hscale : t * q / M^2 = M ^ (-11 / 10 : ℝ) := by
    dsimp only [t, q]
    rw [← Real.rpow_add hM₀, ← Real.rpow_two, ← Real.rpow_sub hM₀]
    congr 1
    norm_num
  have hsqscale : t^2 * q / M^2 = u := by
    dsimp only [t, q, u]
    rw [← Real.rpow_natCast (M ^ (4 / 5 : ℝ)) 2, ← Real.rpow_mul hM₀.le,
      ← Real.rpow_add hM₀, ← Real.rpow_two, ← Real.rpow_sub hM₀]
    congr 1
    norm_num
  have hres : (n : ℝ) * (H * C * (L / M^2)) ≤ error := calc
    _ = P * ((n : ℝ) * L / M^2) := by dsimp [P]; ring
    _ ≤ P * (t * q / M^2) := by gcongr
    _ ≤ _ := by rw [hscale]; simpa only [neg_div] using hreserve
  have hδ : δ ≤ D * u := calc
    _ = ((2 * A) * n + B * (n : ℝ)^2) * L^2 / M^2 := by dsimp [δ]; ring
    _ ≤ ((2 * A) * t^2 + B * t^2) * q / M^2 := by
      have hnt : (n : ℝ) ≤ t^2 := hnCast.trans (le_self_pow₀ (by linarith only [ht]) (by decide))
      gcongr
    _ = _ := by rw [← hsqscale]; dsimp [D]; ring
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := hδ.trans hδsmall
  have hexp : Real.exp δ - 1 ≤ 2 * D * u :=
    (le_abs_self _).trans ((Real.abs_exp_sub_one_le ((abs_of_nonneg hδ₀).trans_le hδ₁)).trans
      (by rw [abs_of_nonneg hδ₀, mul_assoc]; gcongr))
  have hcurve : ((n : ℝ) * (H * C * L / M))^2 ≤ P^2 * u := calc
    _ = P^2 * ((n : ℝ)^2 * L^2 / M^2) := by dsimp [P]; ring
    _ ≤ P^2 * (t^2 * q / M^2) := by gcongr
    _ = _ := by rw [hsqscale]
  have hroot : (Real.sqrt (n : ℝ))⁻¹ ≤ Real.sqrt 2 * M ^ (-2 / 5 : ℝ) := calc
    _ ≤ (Real.sqrt (t / 2))⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr (half_pos ht₀)) (Real.sqrt_le_sqrt hnLow)
    _ = _ := by
      dsimp only [t]
      rw [Real.sqrt_div (by positivity), inv_div, Real.sqrt_eq_rpow (M ^ (4 / 5 : ℝ)), ← Real.rpow_mul hM₀.le]
      rw [div_eq_mul_inv, ← Real.rpow_neg hM₀.le]
      norm_num
  have htail : (n : ℝ) * (11 * Real.exp (-4 * L)) ≤ 11 * u := by
    have hlog' : Real.log M ≤ L := le_self_pow₀ hlog (by decide)
    have he : Real.exp (-4 * L) ≤ M ^ (-2 : ℝ) := by
      rw [Real.rpow_def_of_pos hM₀]
      exact Real.exp_le_exp.mpr (by linarith only [hlog', hlog])
    calc
      _ ≤ t * (11 * M ^ (-2 : ℝ)) := by gcongr
      _ = 11 * M ^ (-6 / 5 : ℝ) := by
        dsimp only [t]
        rw [mul_left_comm, ← Real.rpow_add hM₀]
        congr 2
        norm_num
      _ ≤ 11 * u := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM (by norm_num)) (by norm_num)
  have hinv : M ^ (-1 : ℝ) ≤ u := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  refine ⟨hn, hres, ?_⟩
  intro rate hr
  let W := (2 * q + 10) + δ + rate * ((n : ℝ) * (H * C * L / M)) ^ 2 + Real.log 2
  have hW : W ≤ U * q := by
    have hcap := (mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hcurve hRate)
    have hW₀ : W ≤ 2 * q + (10 + D + rateMax * P^2 + Real.log 2) := by
      dsimp only [W]
      have hδ' := hδ.trans ((mul_le_mul_of_nonneg_left hu₁ hD).trans_eq (mul_one D))
      rw [← mul_assoc rateMax] at hcap
      have hcap' := hcap.trans ((mul_le_mul_of_nonneg_left hu₁
        (show 0 ≤ rateMax * P^2 by positivity)).trans_eq (mul_one _))
      linarith only [hδ', hcap']
    have hlog2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    exact hW₀.trans (by
      dsimp only [U]
      nlinarith only [mul_nonneg (show 0 ≤ 10 + D + rateMax * P^2 + Real.log 2 by positivity)
        (sub_nonneg.mpr hq)])
  have hcoeff : 2 * W / slope + 1 ≤ (2 * U / slope + 1) * q := by
    calc
      _ ≤ 2 * (U * q) / slope + q := add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by norm_num)) hSlope.le) hq
      _ = _ := by ring
  have hconc : (2 * W / slope + 1) * (atom / Real.sqrt (n : ℝ)) ≤
      (2 * U / slope + 1) * (atom * Real.sqrt 2) * u := calc
    _ ≤ ((2 * U / slope + 1) * q) * (atom * (Real.sqrt 2 * M ^ (-2 / 5 : ℝ))) := by
      rw [div_eq_mul_inv atom]
      exact mul_le_mul hcoeff (mul_le_mul_of_nonneg_left hroot hAtom) (by positivity) (by positivity)
    _ = _ := by
      have hqu : q * M ^ (-2 / 5 : ℝ) = u := by
        dsimp only [q, u]
        rw [← Real.rpow_add hM₀]
        congr 1
        norm_num
      rw [← hqu]
      ring
  dsimp only
  change (2 * W / slope + 1) * (atom / Real.sqrt (n : ℝ)) + (Real.exp δ - 1) +
    (n : ℝ) * (11 * Real.exp (-4 * L)) + M ^ (-1 : ℝ) ≤ K * u
  calc
    _ ≤ _ := add_le_add (add_le_add (add_le_add hconc hexp) htail) hinv
    _ = _ := by dsimp only [K]; ring

end QG.Scalar.Microscopic.MainPrefix
