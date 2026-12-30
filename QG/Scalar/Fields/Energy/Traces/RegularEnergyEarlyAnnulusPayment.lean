import QG.Scalar.Integration.Operations.RegisteredReferenceSchedule
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsEnergyMargin

/-! Fixed annulus prices on the earlier regular bandwidth. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Scalar.Integration
open private radialDyad_tendsto StageSchedule.dyadicDepth_eventually
  from QG.Scalar.Integration.Operations.DyadicClockMesh
open private StageSchedule.depth_square_le from QG.Scalar.Integration.Operations.EarlierRegularBandwidth
open private fixedAnnulusRate_nonneg from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsEnergyMargin

private theorem double_early_band_exponent {j m : ℕ} (hm : 0 < m) (hSquare : m ^ 2 ≤ j) :
    j ≤ 2 * (j / m) * m := by
  let q := j / m
  have hmq : m ≤ q := (Nat.le_div_iff_mul_le hm).mpr (by simpa only [pow_two] using hSquare)
  have hq : 1 ≤ q := hm.trans_le hmq
  have hj : j < (q + 1) * m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self q)
  exact hj.le.trans (Nat.mul_le_mul_right m (by omega : q + 1 ≤ 2 * q))

/-- The fixed-cost allowance at the earlier dyadic depth is eventually
bounded by the square root of the exact earlier regular bandwidth. -/
theorem regularBand_sqrt_pays_exponent {A : ScheduleInputs} (S : StageSchedule A) :
    ∀ᶠ j in atTop, r j ^ ScheduleInputs.exponent (S.dyadicDepth j) ≤ Real.sqrt (S.regularBand j) := by
  filter_upwards [S.regularBand_eventually, StageSchedule.depth_square_le S] with j hBand hDepth
  let m := S.dyadicDepth j
  let q := j / m
  have hm : 0 < m := (by decide : 0 < 10).trans_le hDepth.1
  have hJ : (j : ℝ) ≤ 2 * (q : ℝ) * (m : ℝ) := by
    exact_mod_cast double_early_band_exponent hm hDepth.2
  have hExp : (j : ℝ) * ScheduleInputs.exponent m ≤ (q : ℝ) * (1 / 2) := by
    rw [ScheduleInputs.exponent, mul_one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    have hM : 2 * (m : ℝ) ≤ (1 / 2 : ℝ) * ((m : ℝ) + 16) ^ 2 := by
      nlinarith only [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]
    exact hJ.trans (by
      calc
        _ = (q : ℝ) * (2 * (m : ℝ)) := by ring
        _ ≤ (q : ℝ) * ((1 / 2 : ℝ) * ((m : ℝ) + 16) ^ 2) :=
          mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
        _ = _ := by ring)
  change r j ^ ScheduleInputs.exponent m ≤ Real.sqrt (S.regularBand j)
  rw [hBand, r, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp

/-- Pay arbitrary finite costs at the actual earlier depth while choosing
one dyadic start sequence for the original stage tests. -/
theorem existsDyadicStageSchedule_regularBand_sqrt_pays (A : ScheduleInputs)
    (K : ℕ → ℝ) (hK : ∀ m, 0 ≤ K m) :
    ∃ (S : StageSchedule A) (q : ℕ → ℕ),
      (∀ m, S.start m = r (q m)) ∧ (∀ m, q m + 12 ≤ q (m + 1)) ∧
      ∀ᶠ j in atTop, K (S.dyadicDepth j) ≤ Real.sqrt (S.regularBand j) := by
  obtain ⟨T, q, hStart, hGap⟩ := existsDyadicStageSchedule (A.withFixedCost K hK)
  let S := T.beforeFixedCost
  refine ⟨S, q, hStart, hGap, ?_⟩
  filter_upwards [StageSchedule.dyadicDepth_eventually T, radialDyad_tendsto.eventually T.indexEventually,
    regularBand_sqrt_pays_exponent S] with j hDepth hCost hBand
  refine le_trans ?_ hBand
  change K (T.dyadicDepth j) ≤ r j ^ ScheduleInputs.exponent (T.dyadicDepth j)
  rw [hDepth]
  exact (le_max_right _ _).trans ((le_abs_self _).trans (hCost.2.2.2.1 _ (Nat.le_succ _)))

/-- The increasing earlier-order tail retains the exponent from the
integer bandwidth formula. -/
theorem regularBand_early_depth_tail {A : ScheduleInputs} (S : StageSchedule A) :
    ∀ᶠ j in atTop, (S.regularBand j) ^ (-((S.dyadicDepth j : ℝ) ^ 2)) ≤
      (r j) ^ (-(S.dyadicDepth j : ℝ) / 2) := by
  filter_upwards [S.regularBand_eventually, StageSchedule.depth_square_le S] with j hBand hDepth
  let m := S.dyadicDepth j
  let q := j / m
  have hm : 0 < m := (by decide : 0 < 10).trans_le hDepth.1
  have hJ : (j : ℝ) ≤ 2 * (q : ℝ) * (m : ℝ) := by
    exact_mod_cast double_early_band_exponent hm hDepth.2
  have hExp : (q : ℝ) * (-((m : ℝ) ^ 2)) ≤ (j : ℝ) * (-(m : ℝ) / 2) := by
    nlinarith only [mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg (α := ℝ) m)]
  change (S.regularBand j) ^ (-((m : ℝ) ^ 2)) ≤ (r j) ^ (-(m : ℝ) / 2)
  rw [hBand, r,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp

/-- Specialize the fixed-cost construction to the literal Volume IV
sharp inverse at the earlier depth. -/
theorem exists_paid_early_volumeIV_annulus (A : ScheduleInputs) :
    ∃ (D : ∀ m : ℕ, RegularEnergyAnnularCubic units ((max 1 m : ℕ) : ℝ)⁻¹ (max 1 m : ℕ))
      (S : StageSchedule A) (q : ℕ → ℕ),
      (∀ m, S.start m = r (q m)) ∧ (∀ m, q m + 12 ≤ q (m + 1)) ∧
      ∀ᶠ j in atTop,
        let μ := S.dyadicDepth j
        max (regularEnergyPreparedFixedAnnulusRate (D μ) 6)
          (8 / ((max 1 μ : ℕ) : ℝ)⁻¹) ≤ Real.sqrt (S.regularBand j) := by
  let D (m : ℕ) := Classical.choice
    (regularEnergyVolumeIVAnnularCubic_exists units (show 0 < max 1 m from
      (by decide : 0 < 1).trans_le (le_max_left _ _)))
  let K (m : ℕ) := max (regularEnergyPreparedFixedAnnulusRate (D m) 6)
    (8 / ((max 1 m : ℕ) : ℝ)⁻¹)
  have hK (m : ℕ) : 0 ≤ K m := (fixedAnnulusRate_nonneg (D m) 6).trans (le_max_left _ _)
  obtain ⟨S, q, hStart, hGap, hPaid⟩ := existsDyadicStageSchedule_regularBand_sqrt_pays A K hK
  exact ⟨D, S, q, hStart, hGap, hPaid⟩

end QG.Scalar.Fields
