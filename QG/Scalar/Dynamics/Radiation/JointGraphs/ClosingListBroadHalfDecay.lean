import QG.Scalar.Fields.Newton.Cubic.NewtonCubicLocal
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadBandDecay

/-! Summability and scalar prices for the square root of the two-sided decay. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Scattering
open private newton_cubic_dyadic_sum from QG.Scalar.Fields.Newton.Cubic.NewtonCubicLocal

set_option autoImplicit false

/-- The square-root weight is summable on each side of the incident scale. -/
theorem broad_half_sum {c : Constants} {N : ℕ}
    (w : SplittingWindows N c) {L : ℝ} (hL : 0 < L) (I : Finset ℕ) :
    (∑ i ∈ I, Real.sqrt (min (L/idealColourCutRadius w i) (idealColourCutRadius w i/L))) ≤ 8 := by
  classical
  let radius := idealColourCutRadius w
  let term (i : ℕ) := Real.sqrt (min (L/radius i) (radius i/L))
  let low := I.filter (fun i => radius i ≤ L)
  let high := I.filter (fun i => ¬ radius i ≤ L)
  let q := Real.sqrt (1/2:ℝ)
  have hq₀ : 0 ≤ q := Real.sqrt_nonneg _
  have hqUpper : q ≤ 3/4 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hq₁ : q < 1 := hqUpper.trans_lt (by norm_num)
  have hGeo : (1-q)⁻¹ ≤ 4 := by
    rw [← one_div]
    exact (div_le_iff₀ (sub_pos.mpr hq₁)).2 (by linarith only [hqUpper])
  have hSqrtPow (n : ℕ) : Real.sqrt ((1/2:ℝ)^n) = q^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  have hLow : (∑ i ∈ low, term i) ≤ 4 := by
    by_cases hNonempty : low.Nonempty
    · let m := low.max' hNonempty
      have hm : radius m ≤ L := (Finset.mem_filter.mp (low.max'_mem hNonempty)).2
      have hMax (i : ℕ) (hi : i ∈ low) : i ≤ m := Finset.le_max' low i hi
      have hDecay (i : ℕ) (hi : i ∈ low) : term i ≤ q^(m-i) := by
        have hRadius : radius m = radius i * (2:ℝ)^(m-i) := by
          change (2:ℝ)^(w.d+m) = (2:ℝ)^(w.d+i) * (2:ℝ)^(m-i)
          rw [← pow_add]
          congr 1
          have := hMax i hi
          omega
        have hRatio : radius i/L ≤ (1/2:ℝ)^(m-i) := calc
          _ = (radius m/L)/(2:ℝ)^(m-i) := by
            rw [div_div, hRadius]
            exact (mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num))).symm
          _ ≤ 1/(2:ℝ)^(m-i) := div_le_div_of_nonneg_right ((div_le_one hL).2 hm) (by positivity)
          _ = _ := by simp only [one_div, inv_pow]
        exact (Real.sqrt_le_sqrt ((min_le_right _ _).trans hRatio)).trans_eq (hSqrtPow _)
      have hInject : Set.InjOn (fun i : ℕ => m-i) (↑low : Set ℕ) := by
        intro i hi j hj hij
        have hi' := hMax i hi
        have hj' := hMax j hj
        change m-i = m-j at hij
        omega
      refine (Finset.sum_le_sum hDecay).trans (le_trans ?_ hGeo)
      rw [← Finset.sum_image (f := fun k : ℕ => q^k) hInject, ← tsum_geometric_of_lt_one hq₀ hq₁]
      exact (summable_geometric_of_lt_one hq₀ hq₁).sum_le_tsum _ (fun _ _ => by positivity)
    · norm_num [Finset.not_nonempty_iff_eq_empty.mp hNonempty]
  have hHigh : (∑ i ∈ high, term i) ≤ 4 := by
    have hR (i : ℕ) (hi : i ∈ high) : L ≤ radius i :=
      le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)
    have hSum := newton_cubic_dyadic_sum w hL high hR
    simp only [← Real.sqrt_eq_rpow] at hSum
    exact (Finset.sum_le_sum (fun i _ => Real.sqrt_le_sqrt (min_le_left (L/radius i) (radius i/L))))
      |>.trans (hSum.trans hGeo)
  change (∑ i ∈ I, term i) ≤ 8
  rw [← Finset.sum_filter_add_sum_filter_not I (fun i => radius i ≤ L) term]
  exact (add_le_add hLow hHigh).trans_eq (by norm_num)

/-- The first band price with the additional factor for the wider cap. -/
theorem broad_half_decay (p : ℕ) {L s d A : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hd : 0 ≤ d) (hA : 1 ≤ A)
    (hCut : (1+6*L/s)^(p+3)*d ≤ L*A) (hLow : d ≤ L*Real.sqrt (L/s)*A) :
    s⁻¹ * d * (1+L/s)^p * (1+s/L) ≤
      2^(p+1)*A*Real.sqrt (min (L/s) (s/L)) := by
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  by_cases hsL : s ≤ L
  · have hRatio : s/L ≤ 1 := (div_le_one hL).2 hsL
    have hInv : 1 ≤ L/s := (le_div_iff₀ hs).2 (by simpa only [one_mul] using hsL)
    have hMin : min (L/s) (s/L) = s/L := min_eq_right (hRatio.trans hInv)
    have hRoot : s/L ≤ Real.sqrt (s/L) := by
      apply Real.le_sqrt_of_sq_le
      rw [pow_two]
      exact mul_le_of_le_one_right (div_nonneg hs.le hL.le) hRatio
    have hTwo : (2:ℝ) ≤ 2^(p+1) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show 1 ≤ p+1 by omega)
    have hBand := (broad_band_decay p hL hs (u := 1) le_rfl hd hA hCut hLow).1
    rw [hMin] at hBand ⊢
    calc
      _ ≤ (A*(s/L))*2 := mul_le_mul hBand (by linarith only [hRatio]) (by positivity) (by positivity)
      _ = 2*A*(s/L) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hTwo hA₀) hRoot (by positivity) (by positivity)
  · have hLs : L ≤ s := le_of_lt (lt_of_not_ge hsL)
    have hRatio : L/s ≤ 1 := (div_le_one hs).2 hLs
    have hInv : 1 ≤ s/L := (le_div_iff₀ hL).2 (by simpa only [one_mul] using hLs)
    have hMin : min (L/s) (s/L) = L/s := min_eq_left (hRatio.trans hInv)
    have hPow : (1+L/s)^p ≤ (2:ℝ)^p := pow_le_pow_left₀ (by positivity) (by linarith only [hRatio]) _
    have hCancel : s⁻¹*L*(1+s/L) = 1+L/s := by rw [add_comm 1 (L/s)]; field_simp
    rw [hMin]
    calc
      _ ≤ s⁻¹*(L*Real.sqrt (L/s)*A)*(2:ℝ)^p*(1+s/L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left hLow (inv_nonneg.mpr hs.le)) hPow
          (by positivity) (by positivity)) (by positivity)
      _ = (2:ℝ)^p*A*Real.sqrt (L/s)*(s⁻¹*L*(1+s/L)) := by ring
      _ = (2:ℝ)^p*A*Real.sqrt (L/s)*(1+L/s) := by rw [hCancel]
      _ ≤ (2:ℝ)^p*A*Real.sqrt (L/s)*2 :=
        mul_le_mul_of_nonneg_left (by linarith only [hRatio]) (by positivity)
      _ = _ := by rw [pow_succ]; ring

end QG.Scalar.Dynamics.Radiation
