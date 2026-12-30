import QG.Scalar.Laboratory.Controls.ScoreScale

/-! Logarithmic budgets on the physical aperture mesh. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel

private theorem mesh_power_le {R J : ℝ} (hR : 1 ≤ R) {p q : ℕ}
    (hq : 100 * p ≤ q) (hmesh : R ^ q ≤ J) :
    R ^ p ≤ J ^ (1/100 : ℝ) := by
  have h := (pow_le_pow_right₀ hR hq).trans hmesh
  have H := Real.rpow_le_rpow (by positivity) h (show (0 : ℝ) ≤ 1/100 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hR)] at H
  push_cast at H
  rw [show (100 : ℝ) * (p : ℝ) * (1/100) = p by ring, Real.rpow_natCast] at H
  exact H

/-- A fixed polynomial in the resolved aperture radius and number of
modes, with the high carrier rate factor, fits any positive multiple of
the canonical logarithmic budget on a growing mesh. -/
theorem eventually_score_mesh_budget {N : ℕ → ℝ} {q : ℕ → ℕ} (p : ℕ)
    (hn : ∀ᶠ j in atTop, 1 ≤ N j ∧ N j ^ (q j) ≤ (j : ℝ))
    (hq : Tendsto q atTop atTop) {K A : ℝ} (hK : 0 ≤ K) (hA : 0 < A) :
    ∀ᶠ j in atTop, K * (N j)^p * Real.sqrt (carrier j) ≤
      A * Real.log (physicalS j) ^ (1/10 : ℝ) := by
  let L := Real.log 2 ^ (1/100 : ℝ)
  have hL : 0 < L := Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _
  have hlim := (carrier_log_ratio_tendsto (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (1/2 : ℝ) / 500 < 9/100 by norm_num)).const_mul (K / L)
  rw [mul_zero] at hlim
  have hq' := hq.eventually (eventually_ge_atTop (100 * p))
  filter_upwards [hn, hq', eventually_ge_atTop (1 : ℕ), hlim.eventually (gt_mem_nhds hA)]
    with j hj jq j1 hrate
  have hjpos : 0 < (j : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one j1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 0 < Real.log (physicalS j) := by rw [log_physicalS]; positivity
  have hmesh := mesh_power_le hj.1 jq hj.2
  have hpow :
      (j : ℝ) ^ (1/100 : ℝ) * L = Real.log (physicalS j) ^ (1/100 : ℝ) := by
    rw [log_physicalS, Real.mul_rpow hjpos.le hlog2.le]
  have hrate' :
      (K / L) * Real.sqrt (carrier j) ≤ A * Real.log (physicalS j) ^ (9/100 : ℝ) := by
    change K / L * (carrier j ^ (1/2 : ℝ) / Real.log (physicalS j) ^ (9/100 : ℝ)) < A at hrate
    rw [← mul_div_assoc, ← Real.sqrt_eq_rpow] at hrate
    exact (div_lt_iff₀ (Real.rpow_pos_of_pos hlog _)).mp hrate |>.le
  calc
    _ ≤ K * ((j : ℝ) ^ (1/100 : ℝ)) * Real.sqrt (carrier j) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmesh hK) (Real.sqrt_nonneg _)
    _ = (K / L * Real.sqrt (carrier j)) * (Real.log (physicalS j) ^ (1/100 : ℝ)) := by
      rw [← hpow]
      field_simp
    _ ≤ (A * Real.log (physicalS j) ^ (9/100 : ℝ)) *
        Real.log (physicalS j) ^ (1/100 : ℝ) :=
      mul_le_mul_of_nonneg_right hrate' (Real.rpow_nonneg hlog.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hlog]; norm_num

/-- The original priced mesh bounds the aperture radius and the number
of modes once the mesh has at least one step. -/
theorem eventually_pricedMesh_size {c : Constants} {x : Realized c} {w : Field x}
    {d n q steps : ℕ → ℕ} {ξ : ℕ → ℝ} (Z : ∀ j, Lab.Aperture w j (d j))
    (hm : ∀ᶠ j in atTop, Lab.pricedMesh (Z j) (n j) (q j) (steps j) (ξ j)) :
    ∀ᶠ j in atTop, let N := 1 + (Z j).R + (d j : ℝ)
      1 ≤ N ∧ N ^ q j ≤ (j : ℝ) := by
  let N : ℕ → ℝ := fun j => 1 + (Z j).R + (d j : ℝ)
  have hN : ∀ᶠ j in atTop, 1 ≤ N j ∧ N j ^ q j ≤ (j : ℝ) := by
    filter_upwards [hm] with j hj
    have hR := (Z j).finite.1
    have hd : (0 : ℝ) ≤ d j := Nat.cast_nonneg _
    have hsteps : (1 : ℝ) ≤ steps j := by
      cases hs : steps j with
      | zero => simpa [hs] using hj.2.1
      | succ s => exact_mod_cast Nat.succ_pos s
    have hpos : 1 ≤ N j := by dsimp [N]; linarith
    have hle : N j ≤ (Z j).R + (d j : ℝ) + (steps j : ℝ) := by dsimp [N]; linarith
    exact ⟨hpos, (pow_le_pow_left₀ (zero_le_one.trans hpos) hle _).trans hj.2.2⟩
  exact hN

/-- The finite score row bounds pass to all three original two-scale
prices. The restart allows any nonnegative exponent at the same scale. -/
theorem eventually_score_price_scales {N : ℕ → ℝ} {q : ℕ → ℕ} (p : ℕ)
    (hn : ∀ᶠ j in atTop, 1 ≤ N j ∧ N j ^ (q j) ≤ (j : ℝ))
    (hq : Tendsto q atTop atTop) {K A : ℝ} (hK : 0 ≤ K) (hA : 0 < A) :
    ∀ᶠ j in atTop,
      let S := physicalS j
      let M := K * N j ^ p * S⁻¹
      M ≤ A * weakScale S ^ 2 ∧
        M * Real.sqrt (S * carrier j) ≤ A * weakScale S ∧
        ∀ δ : ℝ, 0 ≤ δ → M ≤ weakScale S ^ 2 * S ^ δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlarge : ∀ᶠ j : ℕ in atTop, 1 ≤ Real.log (physicalS j) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.log 2)⁻¹)]
      with j hj
    rw [log_physicalS]
    simpa [hlog2.ne'] using mul_le_mul_of_nonneg_right hj hlog2.le
  have hA' := lt_min hA zero_lt_one
  filter_upwards [eventually_score_mesh_budget p hn hq hK hA', hlarge, hn] with j hj hlog hNj
  let S := physicalS j
  let L := Real.log S
  let F := K * N j ^ p
  have hS : 0 < S := physicalS_pos_score j
  have hS₁ : 1 ≤ S := one_le_pow₀ (by norm_num)
  have hL : 0 < L := zero_lt_one.trans_le hlog
  have hc : 1 ≤ Real.sqrt (carrier j) :=
    (Real.le_sqrt (by norm_num) (zero_le_one.trans (one_le_carrier j))).2 (by simpa using one_le_carrier j)
  have hbA : F * Real.sqrt (carrier j) ≤ A * L ^ (1/10 : ℝ) :=
    hj.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hL.le _))
  have hb1 : F * Real.sqrt (carrier j) ≤ L ^ (1/10 : ℝ) :=
    hj.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (min_le_right A 1) (Real.rpow_nonneg hL.le (1/10 : ℝ)))
  have hpow : L ^ (1/10 : ℝ) ≤ L ^ (1/5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)
  have hsquare : weakScale S ^ 2 = S⁻¹ * L ^ (1/5 : ℝ) := by
    unfold weakScale
    change (S ^ (-1/2 : ℝ) * L ^ (1/10 : ℝ)) ^ 2 = _
    rw [mul_pow, ← Real.rpow_natCast (S ^ (-1/2 : ℝ)), ← Real.rpow_mul hS.le,
      ← Real.rpow_natCast (L ^ (1/10 : ℝ)), ← Real.rpow_mul hL.le]
    rw [show (-1/2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one,
      show (1/10 : ℝ) * (2 : ℕ) = 1/5 by norm_num]
  have hhalf : S⁻¹ * Real.sqrt S = S ^ (-1/2 : ℝ) := by
    rw [← Real.rpow_neg_one, Real.sqrt_eq_rpow, ← Real.rpow_add hS]
    norm_num
  have hF : 0 ≤ F := mul_nonneg hK (pow_nonneg (zero_le_one.trans hNj.1) _)
  change F * S⁻¹ ≤ _ ∧ F * S⁻¹ * Real.sqrt (S * carrier j) ≤ _ ∧ _
  refine ⟨?_, ?_, fun δ hδ => ?_⟩
  · have h := (le_mul_of_one_le_right hF hc).trans hbA
    rw [hsquare]
    calc
      _ ≤ (A * L ^ (1/10 : ℝ)) * S⁻¹ := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hS.le)
      _ ≤ (A * L ^ (1/5 : ℝ)) * S⁻¹ := by gcongr
      _ = _ := by ring
  · unfold weakScale
    rw [Real.sqrt_mul hS.le]
    calc
      _ = (F * Real.sqrt (carrier j)) * (S⁻¹ * Real.sqrt S) := by ring
      _ ≤ (A * L ^ (1/10 : ℝ)) * (S⁻¹ * Real.sqrt S) := by gcongr
      _ = _ := by rw [hhalf]; ring
  · have h := (le_mul_of_one_le_right hF hc).trans hb1
    rw [hsquare]
    calc
      _ ≤ L ^ (1/10 : ℝ) * S⁻¹ := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hS.le)
      _ ≤ S⁻¹ * L ^ (1/5 : ℝ) := by rw [mul_comm]; gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hS₁ hδ)

end QG.Scalar.Laboratory
