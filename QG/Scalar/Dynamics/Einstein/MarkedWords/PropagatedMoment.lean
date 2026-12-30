import QG.Scalar.Fields.Probes.Moments.ResponseInitialSineMoment
import QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells

/-! The clipped removal moment at the original price for either propagated shell type. -/

noncomputable section

namespace QG.Scalar.Fields

open Set QG.ScalarModel QG.ScalarModel.BH QG.Boson
open private response_moment_below_shear_edge from QG.Scalar.Fields.Probes.Moments.ResponseMomentEnclosure
open private response_moment_on_indices response_moment_on_finite_count
  from QG.Scalar.Fields.Probes.Moments.ResponseInitialSineMoment

set_option autoImplicit false

/-- The band and hard-group tests each give the additive clipped moment
at the original price, uniformly over the sector and the increased scale. -/
theorem response_propagated_moment (c : Constants) {C : ℝ} (hC : 1 ≤ C) :
    ∃ D ≥ (0 : ℝ), ∀ {A d : ℝ}, 1 ≤ A → 1 ≤ d → d ^ (3/5 : ℝ) ≤ C*A →
      ∀ {n : ℕ} (k : Shell n), Body.energy c k ≤ C*d →
        ((∃ I : Set ℝ, (responseBandSums c I k).1 ≤ C*d ^ (79/100 : ℝ) ∧
            (responseBandSums c I k).2 ≤ C*d ^ (17/20 : ℝ)) ∨
          (∃ I : Finset (Fin n), I.card ≤ 6 ∧
            Body.energy c k - (∑ i ∈ I, frequency c (k i)) ≤ C*d ^ (2/5 : ℝ))) →
        responseMomentObservable.value n k ≤ D*A ^ (23/15 : ℝ) := by
  classical
  let α : ℝ := 23/15
  let β : ℝ := 8/15
  let edge : ℝ := 2*c.length
  let bandPrice := (C ^ (7/15 : ℝ) * C ^ β + edge ^ β * C) * C ^ α
  let bandCoeff := bandPrice / c.length ^ α
  let U := (2 : ℝ) ^ β / c.length
  let hardPrice := 6 * (2 : ℝ) ^ α + U*C
  let hardCoeff := hardPrice * C ^ α
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hα : 0 ≤ α := by norm_num [α]
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hBandCoeff : 0 ≤ bandCoeff := by dsimp [bandCoeff, bandPrice, edge]; positivity
  refine ⟨max bandCoeff hardCoeff, hBandCoeff.trans (le_max_left _ _), ?_⟩
  intro A d hA hd hPrice n k hEnergy hCase
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  rcases hCase with ⟨I, hOutside, hSecond⟩ | ⟨I, hCount, hRest⟩
  · let main := Finset.univ.filter (fun i : Fin n => frequency c (k i) ∈ I)
    let outer := Finset.univ.filter (fun i : Fin n => frequency c (k i) ∉ I)
    let smallOuter := outer.filter (fun i => ‖k i‖ ≤ 2)
    have hCover (i : Fin n) (hi : ‖k i‖ ≤ 2) : i ∈ main ∨ i ∈ smallOuter := by
      by_cases hin : frequency c (k i) ∈ I
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩)
      · exact Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩, hi⟩)
    have hFreq (i : Fin n) : 0 ≤ frequency c (k i) := mul_nonneg hLength.le (norm_nonneg _)
    have hEdge (i : Fin n) (hi : i ∈ smallOuter) : 0 ≤ frequency c (k i) ∧ frequency c (k i) ≤ edge :=
      ⟨hFreq i, by simpa only [frequency, edge, mul_comm] using
        mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 hLength.le⟩
    have hFirst : (∑ i ∈ main, frequency c (k i)) ≤ C*d :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ main) (fun i _ _ => hFreq i)).trans hEnergy
    have hSquares : (∑ i ∈ main, frequency c (k i) ^ (2 : ℝ)) ≤ C*d ^ (17/20 : ℝ) := by
      simpa only [main, Finset.sum_filter, Real.rpow_two, responseBandSums] using hSecond
    have hOutside' : (∑ i ∈ smallOuter, frequency c (k i)) ≤ C*d ^ (79/100 : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hFreq i)).trans ?_
      simpa only [outer, Finset.sum_filter, ite_not, responseBandSums] using hOutside
    have hMoment : (∑ i ∈ main, frequency c (k i) ^ α) +
        (∑ i ∈ smallOuter, frequency c (k i) ^ α) ≤ bandPrice * A ^ α :=
      response_placement_twoRemoval_moment main smallOuter (fun i => frequency c (k i))
        hd hA₀ hC₀ hC₀ hC₀ hC₀ (by dsimp [edge]; positivity) hPrice
        (fun i _ => hFreq i) hEdge hFirst hSquares hOutside'
    have hUnits (J : Finset (Fin n)) : c.length ^ α * (∑ i ∈ J, ‖k i‖ ^ α) =
        ∑ i ∈ J, frequency c (k i) ^ α := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => (Real.mul_rpow hLength.le (norm_nonneg (k i))).symm)
    calc
      _ ≤ (∑ i ∈ main, ‖k i‖ ^ α) + ∑ i ∈ smallOuter, ‖k i‖ ^ α :=
        response_moment_below_shear_edge k main smallOuter hCover
      _ ≤ (bandPrice * A ^ α) / c.length ^ α := by
        apply (le_div_iff₀ (Real.rpow_pos_of_pos hLength α)).2
        rw [mul_comm _ (c.length ^ α), mul_add, hUnits, hUnits]
        exact hMoment
      _ = bandCoeff * A ^ α := by dsimp only [bandCoeff]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hA₀ _)
  · have hPricePow : d ^ (23/25 : ℝ) ≤ C ^ α * A ^ α := by
      have hh := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hd) _) hPrice hα
      rw [← Real.rpow_mul (zero_le_one.trans hd), Real.mul_rpow hC₀ hA₀] at hh
      simpa only [show (3/5 : ℝ) * α = 23/25 by norm_num [α]] using hh
    have hOne : 1 ≤ C ^ α * A ^ α := (Real.one_le_rpow hd (by norm_num)).trans hPricePow
    have hPower : d ^ (2/5 : ℝ) ≤ C ^ α * A ^ α :=
      (Real.rpow_le_rpow_of_exponent_le hd (by norm_num)).trans hPricePow
    have hRestEnergy : (∑ i ∈ Iᶜ, frequency c (k i)) ≤ C*d ^ (2/5 : ℝ) := by
      change (∑ i, frequency c (k i)) - (∑ i ∈ I, frequency c (k i)) ≤ _ at hRest
      rw [← I.sum_add_sum_compl (fun i => frequency c (k i)), add_sub_cancel_left] at hRest
      exact hRest
    have hTail : (∑ i ∈ Iᶜ, responseRemovalLeg (k i)) ≤ U*C*d ^ (2/5 : ℝ) := by
      rw [mul_assoc]
      exact (response_moment_on_indices c k Iᶜ (by norm_num) (fun i _ => min_le_left 2 ‖k i‖)).trans
        (mul_le_mul_of_nonneg_left hRestEnergy hU)
    change (∑ i, responseRemovalLeg (k i)) ≤ _
    rw [← I.sum_add_sum_compl (fun i => responseRemovalLeg (k i))]
    calc
      _ ≤ 6 * (2 : ℝ) ^ α + U*C*d ^ (2/5 : ℝ) := by
        exact add_le_add (by simpa only [Nat.cast_ofNat] using response_moment_on_finite_count k I hCount) hTail
      _ ≤ hardPrice * (C ^ α * A ^ α) := by
        dsimp only [hardPrice]
        rw [add_mul]
        exact add_le_add (le_mul_of_one_le_right (by positivity) hOne)
          (mul_le_mul_of_nonneg_left hPower (mul_nonneg hU hC₀))
      _ = hardCoeff * A ^ α := by dsimp only [hardCoeff]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hA₀ _)

end QG.Scalar.Fields
