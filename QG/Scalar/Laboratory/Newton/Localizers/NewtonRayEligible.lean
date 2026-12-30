import QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

/-! The outer subtraction guard on large soft Newton shells. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open private outerDyadic outerVisibleCut outerVisible_le_total
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier

set_option autoImplicit false

/-- On the stated soft shells, a comparable visible dyad exists and the
full square frequency clears every price below the Cauchy--Schwarz bound. -/
theorem newton_ray_eligible (c : Constants) (first : ℕ) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ B : ℝ in atTop, ∀ {price : ℝ}, price < 1 / (256 * K) →
      ∀ {n : ℕ} (u : Shell n), Body.energy c u ∈ Icc (B/16) (16*B) →
        (n : ℝ) ≤ K * B^2 → (∀ i, frequency c (u i) ≤ (Real.sqrt B)⁻¹) →
        outerSubtractionEligible c first B price u := by
  filter_upwards [eventually_ge_atTop (outerDyadic first * 128),
    eventually_ge_atTop (K * (128 : ℝ)^2 * 32)] with B hFirst hHidden
  intro price hPrice n u hEnergy hn hSoft
  have hFirstOne : 1 ≤ outerDyadic first := one_le_pow₀ (by norm_num)
  have hB128 : 128 ≤ B := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hFirstOne (by norm_num : 0 ≤ (128 : ℝ))).trans hFirst
  have hBOne : 1 ≤ B := by linarith only [hB128]
  have hB : 0 < B := zero_lt_one.trans_le hBOne
  have hSoftOne : (Real.sqrt B)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hBOne)
  have hCount : Body.energy c u ≤ (n : ℝ) := by
    unfold Body.energy
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hSoft i).trans hSoftOne
      _ = _ := by simp
  have hFive : 5 ≤ n := by
    exact_mod_cast (show (5 : ℝ) ≤ (n : ℝ) by linarith only [hB128, hEnergy.1, hCount])
  have hSmall : outerSmallSquare c B u = ∑ i : Fin n, frequency c (u i)^2 := by
    simp only [outerSmallSquare, hSoft, ite_true]
  have hSquare : (Body.energy c u)^2 ≤ (n : ℝ) * outerSmallSquare c B u := by
    rw [Body.energy, hSmall]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun i => frequency c (u i)))
  have hSquareNonneg : 0 ≤ outerSmallSquare c B u := by rw [hSmall]; positivity
  have hPriceLower : 1 / (256 * K) ≤ outerSmallSquare c B u := calc
    _ = (B/16)^2 / (K * B^2) := by field_simp [hK.ne', hB.ne']; ring
    _ ≤ _ := by
      apply (div_le_iff₀ (mul_pos hK (pow_pos hB 2))).mpr
      rw [mul_comm]
      exact (pow_le_pow_left₀ (by positivity) hEnergy.1 2).trans
        (hSquare.trans (mul_le_mul_of_nonneg_right hn hSquareNonneg))
  obtain ⟨j, hUpper, hNext⟩ := exists_nat_pow_near
    (show 1 ≤ B/64 by linarith only [hB128]) (by norm_num : (1 : ℝ) < 2)
  change outerDyadic j ≤ B/64 at hUpper
  have hLower : B/128 ≤ outerDyadic j := by
    change B/128 ≤ (2 : ℝ)^j
    rw [pow_succ] at hNext
    linarith only [hNext]
  have hMono : StrictMono outerDyadic := fun _ _ h =>
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) h
  have hj : first ≤ j := hMono.le_iff_le.mp
    (((le_div_iff₀ (by norm_num : (0 : ℝ) < 128)).mpr hFirst).trans hLower)
  have hDyadOne : 1 ≤ outerDyadic j := one_le_pow₀ (by norm_num)
  have hCutNonneg : 0 ≤ outerVisibleCut j := by
    unfold outerVisibleCut
    positivity
  have hCutBound : outerVisibleCut j ≤ ((B/128)^2)⁻¹ := by
    unfold outerVisibleCut
    apply inv_anti₀ (by positivity)
    exact (pow_le_pow_left₀ (by positivity) hLower 2).trans
      (pow_le_pow_right₀ hDyadOne (by decide))
  have hInvisible : (n : ℝ) * outerVisibleCut j ≤ B/32 := calc
    _ ≤ (K * B^2) * ((B/128)^2)⁻¹ := mul_le_mul hn hCutBound hCutNonneg (by positivity)
    _ = K * (128 : ℝ)^2 := by field_simp [hB.ne']
    _ ≤ _ := (le_div_iff₀ (by norm_num)).mpr hHidden
  have hTotal : Body.energy c u ≤
      rareReturn_outerVisibleEnergy c (outerVisibleCut j) u + (n : ℝ) * outerVisibleCut j := by
    unfold Body.energy rareReturn_outerVisibleEnergy
    calc
      _ ≤ ∑ i : Fin n, ((if outerVisibleCut j ≤ frequency c (u i) then frequency c (u i) else 0)
          + outerVisibleCut j) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with hi
        · exact le_add_of_nonneg_right hCutNonneg
        · simpa only [zero_add] using (le_of_not_ge hi)
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
  have hCandidate : outerVisibleEligible c first j u :=
    ⟨hj, by linarith only [hB, hUpper, hEnergy.1, hTotal, hInvisible]⟩
  obtain ⟨l, hSelected, -⟩ := outerVisibleSelected_exists c first u ⟨j, hCandidate⟩
  have hjl : j ≤ l := le_of_not_gt fun h => hSelected.2 j h hCandidate
  exact ⟨hFive, hPrice.trans_le hPriceLower, l, hSelected,
    hLower.trans (hMono.monotone hjl),
    (hSelected.1.2.trans (outerVisible_le_total c l u)).trans hEnergy.2⟩

end QG.Scalar.Laboratory
