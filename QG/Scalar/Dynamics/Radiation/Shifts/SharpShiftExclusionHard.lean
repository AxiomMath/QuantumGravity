import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftExclusion
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHardRetained

/-! Rounded costs and fractions of the exact retained hard group. -/

noncomputable section

open Filter Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open private responseBand_outside_nonneg responseBand_outside_single from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftExclusion
open private hardEnergy from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells
open private frequency_nonneg from QG.Scalar.Fields.Occupation.Rounding
open private impulseHardLegs_mem from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHard

variable {c : Constants}

private theorem shifted_hard_group_rounded_cost (c : Constants) {T : ℝ} (hT : 1 ≤ T)
    {n : ℕ} (k : Shell n) :
    let I := impulseHardLegs c T k
    let H := hardEnergy c I k
    H ≤ Guard.A c k ∧ H/2 ≤ Guard.B c k := by
  intro I H
  let h (i : Fin n) := frequency c (k i)
  have hRaw (i : Fin n) (hi : i ∈ I) : 1 ≤ h i := hT.trans
    ((impulseHardLegs_mem c T k i).mp hi).le
  have hRounded (i : Fin n) (hi : i ∈ I) : rounded (h i) = h i := by
    rw [rounded, ite_eq_right (fun hsmall => (not_lt_of_ge (hRaw i hi)) hsmall.2)]
  have hR₀ (i : Fin n) : 0 ≤ rounded (h i) := rounded_nonneg (frequency_nonneg c (k i))
  have hCost₀ (i : Fin n) : 0 ≤ rounded (h i)^2/(1+rounded (h i)) :=
    div_nonneg (sq_nonneg _) (by linarith only [hR₀ i])
  constructor
  · change (∑ i ∈ I, h i) ≤ ∑ i, rounded (h i)
    calc
      _ = ∑ i ∈ I, rounded (h i) := Finset.sum_congr rfl fun i hi => (hRounded i hi).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun i _ _ => hR₀ i)
  · change (∑ i ∈ I, h i)/2 ≤ ∑ i, rounded (h i)^2/(1+rounded (h i))
    rw [Finset.sum_div]
    calc
      _ ≤ ∑ i ∈ I, rounded (h i)^2/(1+rounded (h i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [hRounded i hi]
        have hOne : 1 ≤ h i := hRaw i hi
        apply (div_le_div_iff₀ (by norm_num) (by linarith only [hOne])).mpr
        nlinarith only [mul_nonneg (show 0 ≤ h i by linarith only [hOne]) (sub_nonneg.mpr hOne)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun i _ _ => hCost₀ i)

private theorem shifted_hard_fraction_error {D H O s u : ℝ} (hD : 0 < D) (hH : D/2 ≤ H)
    (hEq : H = D-O) (hS₀ : 0 ≤ s) (hS : s ≤ H) (huH : H ≤ u) (huD : u ≤ D) :
    0 ≤ s/H - s/u ∧ s/H - s/u ≤ 2*O/D := by
  have hH₀ : 0 < H := (half_pos hD).trans_le hH
  have hu := hH₀.trans_le huH
  have hO : 0 ≤ O := by linarith
  have hSplit : s/H - s/u = (s/H)*((u-H)/u) := by field_simp
  have hFrac₀ : 0 ≤ (u-H)/u := div_nonneg (sub_nonneg.mpr huH) hu.le
  rw [hSplit]
  constructor
  · exact mul_nonneg (div_nonneg hS₀ hH₀.le) hFrac₀
  · calc
      _ ≤ (u-H)/u := mul_le_of_le_one_left hFrac₀ ((div_le_one hH₀).mpr hS)
      _ ≤ 2*O/D := by
        apply (div_le_div_iff₀ hu hD).mpr
        calc
          (u-H)*D ≤ O*D := mul_le_mul_of_nonneg_right (by linarith) hD.le
          _ ≤ O*(2*u) := mul_le_mul_of_nonneg_left (by linarith) hO
          _ = _ := by ring

/-- At large widened dyads the old hard group carries at least one quarter of
the ordinary energy in the actual rounded ratio cost. The large legs are
exactly the five or six original hard legs, and their fractions relative to
either energy total differ from the hard-only fractions by a vanishing power. -/
theorem shifted_hard_guard_exclusions (c : Constants) {C C₀ ρ θ : ℝ} (hC : 1 ≤ C) (hC₀ : 0 < C₀)
    (hρθ : ρ < θ/10) (hθ : 0 < θ) (hθ' : θ < 1/10000) :
    ∀ᶠ d : ℝ in atTop, ∀ {n : ℕ} (k : Shell n) (σ : Spins n),
      let T := impulseHardThreshold C₀ d
      let I := impulseHardLegs c T k
      let D := Body.energy c k
      let H := ∑ i ∈ I, frequency c (k i)
      d^(1-ρ)/C ≤ D →
      (responseBandSums c (Ioi T) k).1 ≤ C*d^(1-θ) → impulseHardGroup c T k σ →
      D/4 ≤ Guard.B c k ∧ H ≤ Guard.A c k ∧ Guard.A c k ≤ D ∧
      (∀ (s : Schedule) (base J : ℝ), ¬ Guard.sharp c s base J k) ∧
      (I.card = 5 ∨ I.card = 6) ∧
      (∀ i, i ∈ I ↔ D/20 < frequency c (k i)) ∧
      (∀ i ∉ I, d^(θ/2)*frequency c (k i) ≤ D/40) ∧
      (∀ {u : ℝ}, H ≤ u → u ≤ D → ∀ i ∈ I,
        0 ≤ frequency c (k i)/H - frequency c (k i)/u ∧
        frequency c (k i)/H - frequency c (k i)/u ≤ d^(-(θ/2))) := by
  have hCpos := zero_lt_one.trans_le hC
  have hρ₁ : ρ < 1 := by linarith
  have hSlack : 0 < θ-ρ-θ/2 := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (40*C₀),
    (tendsto_rpow_atTop (sub_pos.mpr hρ₁)).eventually_gt_atTop (256*C),
    (tendsto_rpow_atTop hSlack).eventually_ge_atTop (40*C^2)] with d hd hBig hFloor hGap
  intro n k σ T I D H hDlo hOutside hHard
  let O := (responseBandSums c (Ioi T) k).1
  have hd₀ := zero_lt_one.trans_le hd
  have h40 : 0 < 40*C := by positivity
  have h40₀ : 0 < 40*C₀ := by positivity
  have hT : 1 ≤ T := (le_div_iff₀ h40₀).mpr (by simpa only [one_mul] using hBig)
  have hD256 : 256 < D := ((lt_div_iff₀ hCpos).mpr hFloor).trans_le hDlo
  have hD : 0 < D := (by norm_num : 0 < (256 : ℝ)).trans hD256
  have hO₀ : 0 ≤ O := responseBand_outside_nonneg c k
  have hHO : H = D-O := by
    change hardEnergy c I k = D-O
    have h := impulseHardGroup_outsideSum c T k
    change O = D-hardEnergy c I k at h
    linarith only [h]
  have hMargin : d^(θ/2)*O ≤ D/40 := by
    have hProduct : (40*C^2)*d^(θ/2+(1-θ)) ≤ d^(1-ρ) := by
      calc
        _ ≤ d^(θ-ρ-θ/2)*d^(θ/2+(1-θ)) := mul_le_mul_of_nonneg_right hGap (by positivity)
        _ = _ := by rw [← Real.rpow_add hd₀]; congr 1; ring
    calc
      d^(θ/2)*O ≤ d^(θ/2)*(C*d^(1-θ)) := mul_le_mul_of_nonneg_left hOutside (by positivity)
      _ = (40*C^2)*d^(θ/2+(1-θ))/(40*C) := by rw [Real.rpow_add hd₀]; field_simp
      _ ≤ d^(1-ρ)/(40*C) := div_le_div_of_nonneg_right hProduct h40.le
      _ = (d^(1-ρ)/C)/40 := by ring
      _ ≤ D/40 := div_le_div_of_nonneg_right hDlo (by norm_num)
  have hPow := Real.one_le_rpow hd (half_pos hθ).le
  have hSmallO := (le_mul_of_one_le_left hO₀ hPow).trans hMargin
  have hH : D/2 ≤ H := by linarith only [hHO, hSmallO, hD]
  obtain ⟨hHardA, hHardB⟩ := shifted_hard_group_rounded_cost c hT k
  have hB : D/4 ≤ Guard.B c k := (by linarith only [hH] : D/4 ≤ H/2).trans hHardB
  have hA : Guard.A c k ≤ D := (guardA_bounds c k).2.1
  have hA₀ : 0 ≤ Guard.A c k := (by positivity : 0 ≤ D/2).trans (hH.trans hHardA)
  obtain ⟨hCount, hLegs⟩ := (impulseHardGroup_iff c T k σ).mp hHard
  have hOutsideLeg (i : Fin n) (hi : i ∉ I) : frequency c (k i) ≤ O :=
    responseBand_outside_single c k i (fun h => hi ((impulseHardLegs_mem c T k i).mpr h))
  refine ⟨hB, hHardA, hA, ?_, hCount, ?_, ?_, ?_⟩
  · intro s base J hGuard
    have hQuarter : 4 < D^(1/4 : ℝ) := by
      have hValue : (256 : ℝ)^(1/4 : ℝ) = 4 := calc
        _ = ((4 : ℝ)^4)^(1/4 : ℝ) := by norm_num
        _ = _ := by rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (4 : ℝ))]; norm_num
      exact hValue.symm.trans_lt (Real.rpow_lt_rpow (by norm_num) hD256 (by norm_num))
    have hMain : 4*D^(3/4 : ℝ) < D := calc
      _ < D^(1/4 : ℝ)*D^(3/4 : ℝ) := mul_lt_mul_of_pos_right hQuarter (by positivity)
      _ = D := by rw [← Real.rpow_add hD]; norm_num
    have hSmall := Real.rpow_le_rpow hA₀ hA (by norm_num : 0 ≤ (3/4 : ℝ))
    linarith only [hB, hSmall, hMain, hGuard.2.1]
  · intro i
    constructor
    · intro hi
      exact (by linarith only [hH] : D/20 ≤ (1/10 : ℝ)*H).trans_lt (hLegs i hi).2.1
    · intro hi
      by_contra hNot
      linarith only [hOutsideLeg i hNot, hSmallO, hi, hD]
  · intro i hi
    exact (mul_le_mul_of_nonneg_left (hOutsideLeg i hi) (by positivity)).trans hMargin
  · intro u huH huD i hi
    have hOne : frequency c (k i) ≤ H := Finset.single_le_sum (fun j _ => frequency_nonneg c (k j)) hi
    obtain ⟨hDiff₀, hDiff⟩ := shifted_hard_fraction_error hD hH hHO (frequency_nonneg c (k i)) hOne huH huD
    refine ⟨hDiff₀, hDiff.trans ?_⟩
    have hh : 2*O*d^(θ/2) ≤ D := by linarith only [hMargin, hD]
    rw [Real.rpow_neg hd₀.le, ← one_div]
    exact (div_le_div_iff₀ hD (Real.rpow_pos_of_pos hd₀ _)).mpr (by simpa only [one_mul] using hh)

end QG.Scalar.Dynamics.Radiation
