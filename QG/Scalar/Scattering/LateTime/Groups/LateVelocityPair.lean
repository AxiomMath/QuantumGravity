import QG.Scalar.Scattering.LateTime.Groups.LateVelocityBox
import QG.Scalar.Scattering.PhaseSpace.PairMeasurable

/-! A pointwise shift volume bound for the sum of two unit directions. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering

open ScalarModel

private theorem lateVelocityPair_direction {u v : Space3} (hu : u ≠ 0) {η : ℝ} (hη : 0 ≤ η)
    (h : ‖unitDirection u + unitDirection v‖ ≤ η) :
    ‖unitDirection u - unitDirection (u - v)‖ ≤ 2 * η := by
  have hVec (z : Space3) : ‖z‖ • unitDirection z = z := by
    by_cases hz : z = 0
    · simp [hz]
    · simp only [unitDirection, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
  have hUnit : ‖unitDirection u‖ = 1 := by
    rw [unitDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  let m := ‖u‖ + ‖v‖
  let r := u - v
  have hm : 0 < m := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hu) (norm_nonneg _)
  have hAxis : ‖m • unitDirection u‖ = m := by
    rw [norm_smul, Real.norm_of_nonneg hm.le, hUnit, mul_one]
  have hError : ‖m • unitDirection u - r‖ ≤ ‖v‖ * η := by
    have hIdentity : m • unitDirection u - r = ‖v‖ • (unitDirection u + unitDirection v) := by
      rw [show m = ‖u‖ + ‖v‖ from rfl, add_smul, smul_add, hVec u, hVec v]
      dsimp only [r]
      abel
    rw [hIdentity, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have hRadius : |‖r‖ - m| ≤ ‖v‖ * η := by
    rw [← hAxis, abs_sub_comm]
    exact (abs_norm_sub_norm_le _ _).trans hError
  have hIdentity : m • (unitDirection u - unitDirection r) =
      (m • unitDirection u - r) + (‖r‖ - m) • unitDirection r := by
    rw [smul_sub, sub_smul, hVec r]
    abel
  apply le_of_mul_le_mul_left _ hm
  calc
    m * ‖unitDirection u - unitDirection r‖ = ‖m • (unitDirection u - unitDirection r)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hm.le]
    _ ≤ ‖m • unitDirection u - r‖ + ‖(‖r‖ - m) • unitDirection r‖ := by
      rw [hIdentity]
      exact norm_add_le _ _
    _ ≤ ‖v‖ * η + ‖v‖ * η := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add hError
        ((mul_le_of_le_one_right (abs_nonneg _) (norm_unitDirection_le_one _)).trans hRadius)
    _ = ‖v‖ * (2 * η) := by ring
    _ ≤ m * (2 * η) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)

/-- For a fixed pair the velocity sum has a small shift set, uniformly in the
second momentum and with the first momentum in the closed ball of radius two. -/
theorem late_velocity_pair : ∃ C ≥ (0 : ℝ), ∀ η ∈ Ioc (0 : ℝ) 1,
    ∀ p : Space3 × Space3, ‖p.1‖ ≤ 2 →
      (volume : Measure Space3).real (lateVelocityBad η 1 p) ≤ C * η := by
  obtain ⟨A, hA, hStrip⟩ := late_velocity_strip
  let R := Real.pi * 4 / 3
  let C := 2 * R + 128 * A
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro η hη p hp
  let vol : Measure Space3 := volume
  let L (a : Space3) : Set Space3 := {y | ‖a + y‖ ≤ η}
  let G : Set Space3 := {y | ‖y + p.1‖ ≤ 4 ∧
    ‖unitDirection (y + p.1) - unitDirection (p.1 - p.2)‖ ≤ 2 * η}
  have hBall (a : Space3) : vol (L a) ≤ ENNReal.ofReal (R * η) := by
    rw [show L a = (fun y : Space3 => y + a) ⁻¹' Metric.closedBall (0 : Space3) η by
      ext y
      change ‖a + y‖ ≤ η ↔ y + a ∈ Metric.closedBall (0 : Space3) η
      rw [add_comm a y]
      exact mem_closedBall_zero_iff.symm]
    rw [(measurePreserving_add_right vol a).measure_preimage measurableSet_closedBall.nullMeasurableSet]
    have hcube : η ^ 3 ≤ η := pow_le_of_le_one hη.1.le hη.2 (by decide : 3 ≠ 0)
    calc
      _ = ENNReal.ofReal (R * η ^ 3) := by
        dsimp only [vol, R]
        rw [EuclideanSpace.volume_closedBall_fin_three,
          ← ENNReal.ofReal_pow hη.1.le, ← ENNReal.ofReal_mul (pow_nonneg hη.1.le _)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcube hR)
  have hG : vol G ≤ ENNReal.ofReal (128 * A * η) := by
    have h := hStrip (unitDirection (p.1 - p.2)) p.1 4 (by norm_num) (2 * η) (by positivity [hη.1])
    convert h using 2
    ring
  have hSubset : lateVelocityBad η 1 p ⊆ (L p.1 ∪ L p.2) ∪ G := by
    rintro y ⟨hy, h₁ | h₂ | hDir⟩
    · exact Or.inl (Or.inl h₁)
    · exact Or.inl (Or.inr h₂)
    by_cases hSmall : ‖p.1 + y‖ ≤ η
    · exact Or.inl (Or.inl hSmall)
    have hNe : p.1 + y ≠ 0 := by
      intro hZero
      exact hSmall (by simpa only [hZero, norm_zero] using hη.1.le)
    have hDiff : (p.1 + y) - (p.2 + y) = p.1 - p.2 := by abel
    have hDir' := lateVelocityPair_direction hNe hη.1.le (by simpa only [one_smul] using hDir)
    rw [hDiff] at hDir'
    exact Or.inr ⟨(norm_add_le _ _).trans (by linarith only [hy, hp]),
      by simpa only [add_comm p.1 y] using hDir'⟩
  have hBound : vol (lateVelocityBad η 1 p) ≤ ENNReal.ofReal (C * η) := by
    calc
      _ ≤ vol ((L p.1 ∪ L p.2) ∪ G) := measure_mono hSubset
      _ ≤ vol (L p.1) + vol (L p.2) + vol G :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ ENNReal.ofReal (R * η) + ENNReal.ofReal (R * η) + ENNReal.ofReal (128 * A * η) :=
        add_le_add (add_le_add (hBall _) (hBall _)) hG
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity [hη.1]) (by positivity [hη.1]),
          ← ENNReal.ofReal_add (by positivity [hη.1]) (by positivity [hη.1])]
        congr 1
        dsimp only [C]
        ring
  change (vol (lateVelocityBad η 1 p)).toReal ≤ C * η
  rw [← ENNReal.toReal_ofReal (mul_nonneg hC hη.1.le)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound

end QG.Scalar.Scattering
