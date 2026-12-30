import QG.Spectral.Powers

/-! Spectral interpolation for the centred energy of the incident column. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral

/-- A nearby column with controlled centred energy supplies the low-energy
estimate. The order-16 graph of the incident column controls its own tail. -/
theorem newton_momentum_interpolation {H : Hilbert} (E : Spectrum H)
    (he : E.nonnegative) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∀ᶠ L : ℝ in atTop, ∀ {a : ℝ}, 0 ≤ a → a ≤ D * L → ∀ {u v y : H.E},
      E.graphBound 16 u (C * L ^ 16) → ‖u - v‖ ≤ C * L ^ (-(7/8) : ℝ) →
      Graph E.operator v y → ‖y - a • v‖ ≤ C * L ^ (1/8 : ℝ) →
      ∃ g, Graph E.operator u g ∧ ‖g - a • u‖ ≤ Real.sqrt (Real.sqrt L) := by
  let M := (1 + D) * C
  have hM : 0 ≤ M := mul_nonneg (by positivity) hC
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show 0 < (1/16 : ℝ) by norm_num)).eventually_ge_atTop (M + C + M)]
    with L hL hLarge
  intro a ha haL u v y huz huv hv hy
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let R := L ^ (17/16 : ℝ)
  have hLR : L ≤ R := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hL (show (1 : ℝ) ≤ 17/16 by norm_num))
  have hR : 0 < R := hL₀.trans_le hLR
  let q : ℝ → ℂ := fun e => ((e + -a : ℝ) : ℂ)
  have hq : Measurable q := by dsimp [q]; fun_prop
  let low := ind (Icc (0 : ℝ) R) * q
  let high := ind (Ioi R) * q
  have hI := indBB (measurableSet_Icc (a := (0 : ℝ)) (b := R))
  have hJ := indBB (measurableSet_Ioi (a := R))
  have hLowMeas : Measurable low := hI.1.mul hq
  have hHighMeas : Measurable high := hJ.1.mul hq
  have haR : a ≤ D * R := haL.trans (mul_le_mul_of_nonneg_left hLR hD)
  have hLowBound (e : ℝ) : ‖low e‖ ≤ (1 + D) * R := by
    by_cases hs : e ∈ Icc (0 : ℝ) R
    · simp only [low, Pi.mul_apply, ind, indicator_of_mem hs, Pi.one_apply, one_mul,
        q, Complex.norm_real, Real.norm_eq_abs]
      calc
        |e + -a| ≤ e + a := by
          simpa only [abs_neg, abs_of_nonneg hs.1, abs_of_nonneg ha] using abs_add_le e (-a)
        _ ≤ (1 + D) * R := by linarith [hs.2]
    · simpa [low, ind, hs] using (show 0 ≤ (1 + D) * R by positivity)
  have hLowBB : IsBoundedBorel low := ⟨hLowMeas, (1 + D) * R, hLowBound⟩
  have hV : Graph (E.mult q) v (y - a • v) := by
    simpa only [q, neg_smul, sub_eq_add_neg] using (shiftGraph E (-a) v y).mpr hv
  have hLowV : E.bounded low v = E.bounded (ind (Icc (0 : ℝ) R)) (y - a • v) :=
    graphUnique (graphBounded E hLowBB v) (boundedAfterGraph hq hI hV)
  have hContract : ‖E.bounded (ind (Icc (0 : ℝ) R))‖ ≤ 1 := by
    apply boundedNorm E hI zero_le_one
    intro e
    by_cases hs : e ∈ Icc (0 : ℝ) R <;> simp [ind, hs]
  have hLowEq : E.bounded low u =
      E.bounded low (u - v) + E.bounded (ind (Icc (0 : ℝ) R)) (y - a • v) := by
    rw [map_sub, ← hLowV, sub_add_cancel]
  have hLowNorm : ‖E.bounded low u‖ ≤ ((1 + D) * R) * ‖u - v‖ + ‖y - a • v‖ := by
    rw [hLowEq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (E.bounded low).le_of_opNorm_le (boundedNorm E hLowBB (by positivity) hLowBound) _
    · simpa only [one_mul] using (E.bounded _).le_of_opNorm_le hContract (y - a • v)
  obtain ⟨m, hm, hmNorm⟩ := huz
  let B := (1 + D) / R ^ 15
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hHighBound : ∀ᵐ e ∂E.law u, ‖high e‖ ≤ B * ‖powerSymbol 16 e‖ := by
    apply ae_of_all
    intro e
    by_cases hs : e ∈ Ioi R
    · have hRe : R < e := hs
      have he₀ : 0 ≤ e := hR.le.trans hRe.le
      have hPe : 0 ≤ 1 + e := by positivity
      simp only [high, Pi.mul_apply, ind, indicator_of_mem hs, Pi.one_apply, one_mul,
        q, powerSymbol, Real.rpow_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hPe 16), B]
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hR 15)]
      calc
        |e + -a| * R ^ 15 ≤ (e + a) * R ^ 15 := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR.le _)
          simpa only [abs_neg, abs_of_nonneg he₀, abs_of_nonneg ha] using abs_add_le e (-a)
        _ ≤ ((1 + D) * e) * R ^ 15 := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hR.le _)
          linarith [haR.trans (mul_le_mul_of_nonneg_left hRe.le hD)]
        _ = (1 + D) * (e * R ^ 15) := by ring
        _ ≤ (1 + D) * (1 + e) ^ 16 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc
            e * R ^ 15 ≤ e * e ^ 15 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hRe.le _) he₀
            _ = e ^ 16 := by ring
            _ ≤ (1 + e) ^ 16 := pow_le_pow_left₀ he₀ (by linarith) _
    · simpa [high, ind, hs] using (mul_nonneg hB (norm_nonneg (powerSymbol 16 e)))
  obtain ⟨z, hz, hzNorm⟩ := graphOfDomination hHighMeas (powerMeas 16) hm hB hHighBound
  have hSum : low + high =ᵐ[E.law u] q := by
    filter_upwards [positiveAE he u] with e he₀
    by_cases h : e ≤ R
    · simp [low, high, ind, he₀, h, not_lt_of_ge h]
    · simp [low, high, ind, he₀, h, lt_of_not_ge h]
  let w := E.bounded low u + z
  have hW : Graph (E.mult q) u w :=
    (graphCongr E (hLowMeas.add hHighMeas) hq hSum).mp
      (graphAdd hLowMeas hHighMeas (graphBounded E hLowBB u) hz)
  refine ⟨w + a • u, (shiftGraph E (-a) u _).mp ?_, ?_⟩
  · simpa only [neg_smul, add_neg_cancel_right] using hW
  rw [add_sub_cancel_right]
  have hLowRate : R * L ^ (-(7/8) : ℝ) = L ^ (3/16 : ℝ) := by
    dsimp [R]
    rw [← Real.rpow_add hL₀]
    norm_num
  have hHighRate : L ^ (16 : ℕ) / R ^ (15 : ℕ) = L ^ (1/16 : ℝ) := by
    dsimp [R]
    rw [← Real.rpow_natCast L 16, ← Real.rpow_mul_natCast hL₀.le, ← Real.rpow_sub hL₀]
    norm_num
  have hLowFinal : ‖E.bounded low u‖ ≤ M * L ^ (3/16 : ℝ) + C * L ^ (3/16 : ℝ) := by
    refine hLowNorm.trans (add_le_add ?_ ?_)
    · calc
        ((1 + D) * R) * ‖u - v‖ ≤ ((1 + D) * R) * (C * L ^ (-(7/8) : ℝ)) :=
          mul_le_mul_of_nonneg_left huv (by positivity)
        _ = M * L ^ (3/16 : ℝ) := by rw [← hLowRate]; dsimp [M]; ring
    · exact hy.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) hC)
  have hHighFinal : ‖z‖ ≤ M * L ^ (3/16 : ℝ) := by
    calc
      ‖z‖ ≤ B * (C * L ^ 16) := hzNorm.trans (mul_le_mul_of_nonneg_left hmNorm hB)
      _ = M * L ^ (1/16 : ℝ) := by rw [← hHighRate]; dsimp [B, M]; ring
      _ ≤ M * L ^ (3/16 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) hM
  calc
    ‖w‖ ≤ (M * L ^ (3/16 : ℝ) + C * L ^ (3/16 : ℝ)) + M * L ^ (3/16 : ℝ) :=
      (norm_add_le _ _).trans (add_le_add hLowFinal hHighFinal)
    _ = (M + C + M) * L ^ (3/16 : ℝ) := by ring
    _ ≤ L ^ (1/16 : ℝ) * L ^ (3/16 : ℝ) :=
      mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hL₀.le _)
    _ = Real.sqrt (Real.sqrt L) := by
      rw [← Real.rpow_add hL₀, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hL₀.le]
      norm_num

end QG.Scalar.Laboratory
