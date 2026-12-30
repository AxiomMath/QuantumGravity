import QG.Scalar.Fields.Newton.Cubic.NewtonCubicLocal
import QG.Scalar.Integration.Splitting.RegisteredSplittingWindows
import QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption

/-! Uniform summation of the stage prices on the two sides of the incident radius. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields Scattering Canonical.RadialDelay Radiation
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open QG.Scalar.Integration.RegisteredQuiet (scaleCost)
open private newton_cubic_dyadic_sum from QG.Scalar.Fields.Newton.Cubic.NewtonCubicLocal
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption

set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem middle_dyadic_below {N : ℕ} {c : Constants} (w : SplittingWindows N c)
    {L : ℝ} (hL : 0 < L) (I : Finset ℕ) (hR : ∀ i ∈ I, idealColourCutRadius w i ≤ L) :
    (∑ i ∈ I, (idealColourCutRadius w i/L)^(1/2 : ℝ)) ≤ (1-(1/2 : ℝ)^(1/2 : ℝ))⁻¹ := by
  classical
  let q := (1/2 : ℝ)^(1/2 : ℝ)
  have hq : 0 ≤ q := by positivity
  have hq₁ : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  by_cases hNonempty : I.Nonempty
  · let m := I.max' hNonempty
    have hm := hR m (Finset.max'_mem I hNonempty)
    have hMax (i : ℕ) (hi : i ∈ I) : i ≤ m := Finset.le_max' I i hi
    have hDecay (i : ℕ) (hi : i ∈ I) :
        (idealColourCutRadius w i/L)^(1/2 : ℝ) ≤ q^(m-i) := by
      have hEq : idealColourCutRadius w m = idealColourCutRadius w i * (2 : ℝ)^(m-i) := by
        unfold idealColourCutRadius
        rw [← pow_add]
        congr 1
        have := hMax i hi
        omega
      have hRatio : idealColourCutRadius w i/L ≤ (1/2 : ℝ)^(m-i) := calc
        _ = (idealColourCutRadius w m/L)/(2 : ℝ)^(m-i) := by
          have hTwo : (2 : ℝ)^(m-i) ≠ 0 := by positivity
          rw [hEq]
          field_simp
        _ ≤ 1/(2 : ℝ)^(m-i) :=
          div_le_div_of_nonneg_right ((div_le_one hL).mpr hm) (by positivity)
        _ = _ := by rw [one_div, one_div, inv_pow]
      refine (Real.rpow_le_rpow (div_nonneg (zero_le_one.trans (idealColourCut_radius_one w i))
        hL.le) hRatio (by norm_num)).trans_eq ?_
      dsimp only [q]
      rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hInject : Set.InjOn (fun i : ℕ => m-i) (↑I : Set ℕ) := by
      intro i hi j hj hEq
      have hi' := hMax i hi
      have hj' := hMax j hj
      change m-i = m-j at hEq
      omega
    refine (Finset.sum_le_sum hDecay).trans ?_
    rw [← Finset.sum_image (f := fun k : ℕ => q^k) hInject, ← tsum_geometric_of_lt_one hq hq₁]
    exact (summable_geometric_of_lt_one hq hq₁).sum_le_tsum _ (fun _ _ => by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hNonempty, Finset.sum_empty]
    exact inv_nonneg.mpr (sub_nonneg.mpr hq₁.le)

private theorem middle_stage_log {t : ℝ} (ht : 1 ≤ t) :
    wickVertexDyadicStageLength t ≤ 2 + Real.log t := by
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log t by
    positivity [Real.log_nonneg ht])
  unfold wickVertexDyadicStageLength
  linarith only [hlog]

private theorem middle_far_factor {L R : ℝ} (hL : 0 < L) (hR : L^5 ≤ R) :
    R^(1/4 : ℝ) * (L/R)^(1/2 : ℝ) ≤ L^(-(3/4) : ℝ) := by
  have hR₀ : 0 < R := (pow_pos hL 5).trans_le hR
  calc
    _ = L^(1/2 : ℝ) * R^(-(1/4) : ℝ) := by
      rw [Real.div_rpow hL.le hR₀.le, div_eq_mul_inv (L^(1/2 : ℝ)) (R^(1/2 : ℝ)),
        ← Real.rpow_neg hR₀.le]
      calc
        _ = L^(1/2 : ℝ) * (R^(1/4 : ℝ) * R^(-(1/2) : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hR₀]; norm_num
    _ ≤ L^(1/2 : ℝ) * (L^5)^(-(1/4) : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (pow_pos hL 5) hR (by norm_num))
        (Real.rpow_nonneg hL.le _)
    _ = _ := by rw [← Real.rpow_natCast_mul hL.le, ← Real.rpow_add hL]; norm_num

/-- The sum of the stage-weighted prices across all dyadic radii is
small compared with the square root of the stage at the radial scale. -/
theorem middle_dyadic_price {N j₀ : ℕ} {c : Constants} {W : Windows} {w : SplittingWindows N c}
    (hw : Scheduled W j₀ w) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ I : Finset ℕ,
      (∑ i ∈ I, wickVertexDyadicStageLength (w.J i)^p *
        min (L/idealColourCutRadius w i) (idealColourCutRadius w i/L)) ≤
        ε * Real.sqrt (1+(W.stage (L^5) : ℝ)) := by
  classical
  let M := (1-(1/2 : ℝ)^(1/2 : ℝ))⁻¹
  have hM : 0 < M := inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)))
  let δ := (ε/2)/M
  have hδ : 0 < δ := div_pos (half_pos hε) hM
  have hNear : ∀ᶠ t : ℝ in atTop, scaleCost t^p ≤ δ * t^(1/2 : ℝ) := by
    simpa only [mul_one] using scaleCost_pow_eventually_le one_pos
      (by norm_num : (0 : ℝ) < 1/2) hδ p
  have hFar : ∀ᶠ r : ℝ in atTop, scaleCost r^p ≤ r^(1/4 : ℝ) := by
    simpa only [mul_one, one_mul] using scaleCost_pow_eventually_le one_pos
      (by norm_num : (0 : ℝ) < 1/4) one_pos p
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hFar
  have hStageTop : Tendsto (fun L : ℝ => (W.stage (L^5) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (W.unbounded.comp (tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)))
  have hFarSmall := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3/4)).eventually_le_const hδ
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop R₀, hStageTop.eventually hNear,
    hFarSmall] with L hL hLR hNear hFarSmall
  intro I
  let R := idealColourCutRadius w
  let ℓ (i : ℕ) := wickVertexDyadicStageLength (w.J i)
  let T : ℝ := W.stage (L^5)
  let S := Real.sqrt (1+T)
  let price (i : ℕ) := ℓ i^p * min (L/R i) (R i/L)
  have hL₀ := zero_lt_one.trans_le hL
  have hL₅ : L ≤ L^5 := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 5)
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hS : 1 ≤ S := by
    change 1 ≤ Real.sqrt (1+T)
    exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right hT))
  have hR (i : ℕ) : 0 < R i := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hJ (i : ℕ) : 1 ≤ w.J i := (by norm_num : (1 : ℝ) ≤ 3).trans (w.stage i).1
  have hℓ (i : ℕ) : 0 ≤ ℓ i := zero_le_one.trans (idealColourCut_stage w i).1
  have hPrice₀ : 0 ≤ δ*S := mul_nonneg hδ.le (zero_le_one.trans hS)
  have hNearPrice (i : ℕ) (hi : R i ≤ L^5) : ℓ i^p ≤ δ*S := by
    have hIndex : w.J i ≤ T := by
      rw [hw.index]
      exact Nat.cast_le.mpr (W.increasing hi)
    have hLog := Real.log_le_log (zero_lt_one.trans_le (hJ i))
      (show w.J i ≤ 2 + T by linarith only [hIndex])
    calc
      _ ≤ scaleCost T ^ p := pow_le_pow_left₀ (hℓ i) (by
        unfold scaleCost
        linarith only [middle_stage_log (hJ i), hLog]) p
      _ ≤ δ * T^(1/2 : ℝ) := hNear
      _ ≤ δ*S := by
        rw [← Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)) hδ.le
  have hFarPrice (i : ℕ) (hi : L^5 < R i) : ℓ i^p ≤ (R i)^(1/4 : ℝ) := by
    have hLog₁ := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (hJ i))
    have hLog₂ : Real.log (1+R i) ≤ Real.log (2+R i) :=
      Real.log_le_log (by positivity [hR i]) (by linarith)
    have hLength : ℓ i ≤ scaleCost (R i) := by
      unfold scaleCost
      have hIndex : w.J i ≤ 1 + Real.log (1+R i) := (w.stage i).2
      linarith only [middle_stage_log (hJ i), hLog₁, hLog₂, hIndex]
    exact (pow_le_pow_left₀ (hℓ i) hLength p).trans (hR₀ _ (hLR.trans (hL₅.trans hi.le)))
  have hSqrtRatio {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) : t ≤ t^(1/2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one t]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num)
  have hBelow (i : ℕ) (hi : R i ≤ L) : price i ≤ (δ*S) * (R i/L)^(1/2 : ℝ) := by
    have ht := div_pos (hR i) hL₀
    calc
      _ ≤ ℓ i^p * (R i/L) := mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg (hℓ i) _)
      _ ≤ (δ*S) * (R i/L) := mul_le_mul_of_nonneg_right (hNearPrice i (hi.trans hL₅)) ht.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (hSqrtRatio ht ((div_le_one hL₀).mpr hi)) hPrice₀
  have hAbove (i : ℕ) (hi : L ≤ R i) : price i ≤ (δ*S) * (L/R i)^(1/2 : ℝ) := by
    let t := L/R i
    have ht : 0 < t := div_pos hL₀ (hR i)
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg (hℓ i) _)).trans ?_
    change ℓ i^p * t ≤ (δ*S) * t^(1/2 : ℝ)
    by_cases hCut : R i ≤ L^5
    · exact mul_le_mul (hNearPrice i hCut) (hSqrtRatio ht ((div_le_one (hR i)).mpr hi)) ht.le hPrice₀
    · have hFactor : ℓ i^p * t^(1/2 : ℝ) ≤ δ*S :=
        ((mul_le_mul_of_nonneg_right (hFarPrice i (lt_of_not_ge hCut)) (Real.rpow_nonneg ht.le _)).trans
          (middle_far_factor hL₀ (le_of_not_ge hCut))).trans
          (hFarSmall.trans (le_mul_of_one_le_right hδ.le hS))
      calc
        _ = (ℓ i^p * t^(1/2 : ℝ)) * t^(1/2 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add ht, show (1/2 : ℝ) + 1/2 = 1 by norm_num, Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right hFactor (Real.rpow_nonneg ht.le _)
  let I₁ := I.filter (fun i => R i ≤ L)
  let I₂ := I.filter (fun i => ¬R i ≤ L)
  have hI₁ (i : ℕ) (hi : i ∈ I₁) : R i ≤ L := (Finset.mem_filter.mp hi).2
  have hI₂ (i : ℕ) (hi : i ∈ I₂) : L ≤ R i := le_of_not_ge (Finset.mem_filter.mp hi).2
  have hSum₁ : ∑ i ∈ I₁, price i ≤ (δ*S)*M := calc
    _ ≤ ∑ i ∈ I₁, (δ*S) * (R i/L)^(1/2 : ℝ) := Finset.sum_le_sum fun i hi => hBelow i (hI₁ i hi)
    _ = (δ*S) * ∑ i ∈ I₁, (R i/L)^(1/2 : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (middle_dyadic_below w hL₀ I₁ hI₁) hPrice₀
  have hSum₂ : ∑ i ∈ I₂, price i ≤ (δ*S)*M := calc
    _ ≤ ∑ i ∈ I₂, (δ*S) * (L/R i)^(1/2 : ℝ) := Finset.sum_le_sum fun i hi => hAbove i (hI₂ i hi)
    _ = (δ*S) * ∑ i ∈ I₂, (L/R i)^(1/2 : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (newton_cubic_dyadic_sum w hL₀ I₂ hI₂) hPrice₀
  change (∑ i ∈ I, price i) ≤ ε*S
  calc
    _ = (∑ i ∈ I₁, price i) + (∑ i ∈ I₂, price i) :=
      (Finset.sum_filter_add_sum_filter_not I (fun i => R i ≤ L) price).symm
    _ ≤ (δ*S)*M + (δ*S)*M := add_le_add hSum₁ hSum₂
    _ = 2*(δ*M)*S := by ring
    _ = _ := by rw [show δ*M = ε/2 from div_mul_cancel₀ _ hM.ne']; ring

end QG.Scalar.Dynamics.Einstein
