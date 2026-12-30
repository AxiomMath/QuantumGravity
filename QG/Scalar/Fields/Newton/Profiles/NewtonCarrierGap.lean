import QG.Canonical.CellRegion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exclusion of the carrier by finite interval energy tests. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Canonical.RadialDelay

set_option autoImplicit false

/-- At energy at least `b * L`, a carrier interval would supply at least
`b * L^2 / 4` energy in one comoving test interval. -/
theorem newton_carrier_gap (c : Constants) (W : Windows) (start : ℝ)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ (I : Finset (Set ℝ)),
      (∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi - lo ≤ δ → ∃ s ∈ I, Icc lo hi ⊆ s) →
      ∀ {n : ℕ} {k : Shell n}, b * L ≤ energy c k →
        (∀ s ∈ I, (∑ j, s.indicator id (legEnergy c (L • k j))) ≤ b * L^2 / 8) →
          ¬ Canonical.CellRegion.carrier c W start k := by
  classical
  let K := b ^ (-(3 / 2 : ℝ))
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).eventually_ge_atTop (K / δ)]
    with L hL hRate
  intro I hCover n k hEnergy hTests hCarrier
  have hWidth : L * (b * L) ^ (-(3 / 2 : ℝ)) ≤ δ := by
    calc
      _ = K * L ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow hb.le hL.le]
        change L * (K * L ^ (-(3 / 2 : ℝ))) = _
        rw [mul_left_comm]
        congr 1
        calc
          _ = L ^ (1 : ℝ) * L ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hL]; norm_num
      _ ≤ δ := by
        rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hL _)]
        exact ((div_le_iff₀ hδ).mp hRate).trans_eq (mul_comm _ _)
  rcases hCarrier with ⟨_, _, _, _, lo, hi, hlo, hle, _, hlen, hMass⟩
  have hSpan : L * hi - L * lo ≤ δ := calc
    _ = L * (hi - lo) := by ring
    _ ≤ L * (energy c k) ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hlen hL.le
    _ ≤ L * (b * L) ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (mul_pos hb hL) hEnergy (by norm_num)) hL.le
    _ ≤ δ := hWidth
  obtain ⟨s, hs, hSub⟩ :=
    hCover (L * lo) (L * hi) (mul_nonneg hL.le hlo) (mul_le_mul_of_nonneg_left hle hL.le) hSpan
  have hLeg (p : Space3) : 0 ≤ legEnergy c p := div_nonneg
    (mul_nonneg c.quantum.le (norm_nonneg _)) (Real.sqrt_nonneg _)
  have hLegScale (p : Space3) : legEnergy c (L • p) = L * legEnergy c p := by
    rw [legEnergy, legEnergy, norm_smul, Real.norm_of_nonneg hL.le]
    ring
  let J := Finset.univ.filter (fun j : Fin n => legEnergy c (k j) ∈ Icc lo hi)
  have hSum : L * (∑ j ∈ J, legEnergy c (k j)) ≤
      ∑ j, s.indicator id (legEnergy c (L • k j)) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ j ∈ J, s.indicator id (legEnergy c (L • k j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        have hjScale : legEnergy c (L • k j) ∈ s := hSub (by
          rw [hLegScale]
          exact ⟨mul_le_mul_of_nonneg_left hj'.1 hL.le, mul_le_mul_of_nonneg_left hj'.2 hL.le⟩)
        rw [indicator_of_mem hjScale, id_eq, hLegScale]
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
        intro j _ _
        by_cases hj : legEnergy c (L • k j) ∈ s
        · simpa only [indicator_of_mem hj, id_eq] using hLeg (L • k j)
        · rw [indicator_of_notMem hj]
  have hLower : b * L^2 / 4 ≤ L * (∑ j ∈ J, legEnergy c (k j)) := calc
    _ = L * (b * L / 4) := by ring
    _ ≤ L * (energy c k / 4) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hEnergy (by norm_num)) hL.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hMass hL.le
  have hContr := hLower.trans (hSum.trans (hTests s hs))
  have hPositive : 0 < b * L^2 := by positivity
  linarith only [hContr, hPositive]

end QG.Scalar.Fields
