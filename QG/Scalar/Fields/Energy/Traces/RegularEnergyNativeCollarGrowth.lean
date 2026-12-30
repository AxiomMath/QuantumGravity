import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarStage
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeCoordinateProfile

/-! Fixed polynomial operations preserve the collar prices on the physical dyads. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Nat

namespace QG.Scalar.Fields

open ScalarModel QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule r)
open private fixedAnnulusRate_nonneg from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsEnergyMargin
open private tubeRatio_subpower_const tubeRatio_subpower_add tubeRatio_subpower_max
  tubeRatio_subpower_mul tubeRatio_subpower_pow tubeRatio_subpower_sum
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private tubeRatio_subpower_of_paid_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio
open private scheduledTube_ball_volume_subpower
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeCoordinateProfile

set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096

private theorem nativeCollar_sqrt_subpower {F : ℕ → ℝ} (hF : subpower atTop r F 0) :
    subpower atTop r (fun j => Real.sqrt (F j)) 0 := by
  have hAbs : subpower atTop r (fun j => |F j|) 0 := by
    intro ε hε
    simpa only [abs_abs] using hF ε hε
  apply tubeRatio_subpower_of_paid_le (tubeRatio_subpower_add (tubeRatio_subpower_const 1) hAbs)
  refine Filter.Eventually.of_forall fun j => ⟨Real.sqrt_nonneg _, ?_⟩
  refine (Real.sqrt_le_sqrt (le_abs_self _)).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  nlinarith only [abs_nonneg (F j), sq_nonneg |F j|]

/-- The explicit stage derivative costs are subpower at the physical dyads
when the fixed entrance and bank costs, the actual annular inverse, and the
installed rank are paid. -/
theorem nativeCollar_stage_price_subpower (s : Schedule) (S : ∀ j, Stage s j)
    {lo hi : ℕ → ℝ} (D : ∀ j, RegularEnergyAnnularCubic ScalarModel.BH.units (lo j) (hi j))
    (H ε C α d R M Ca Cm : ℕ → ℝ)
    (hPos : ∀ j, 1 ≤ H j ∧ 0 < ε j ∧ 0 < α j ∧ 2 ≤ M j ∧ 0 ≤ R j)
    (hH : subpower atTop r H 0) (hε : subpower atTop r (fun j => (ε j)⁻¹) 0)
    (hC : subpower atTop r C 0) (hα : subpower atTop r (fun j => (α j)⁻¹) 0)
    (hd : subpower atTop r (fun j => (d j)⁻¹) 0) (hR : subpower atTop r R 0)
    (hM : subpower atTop r M 0) (hCa : subpower atTop r Ca 0) (hCm : subpower atTop r Cm 0)
    (hAnnulus : ∀ᶠ j in atTop, regularEnergyPreparedFixedAnnulusRate (D j) 6 ≤ Real.sqrt (s.band j))
    (hProbe : subpower atTop r (fun j => nativeCollarProbePrice (S j)) 0)
    (hRank : subpower atTop r (fun j => ((S j).modes.d : ℝ)) 0) (m : ℕ) :
    subpower atTop r (fun j => nativeCollarStagePrice (S j) (D j) (H j) (ε j) (C j) (α j) (d j)
      (R j) (M j) (Ca j) (Cm j) m) 0 := by
  have hBand := (s.slow s.band (by simp)).2.1
  have hWeight : subpower atTop r (fun j => nativeCollarEnergyWeight s j) 0 := by
    have hEq (j : ℕ) : nativeCollarEnergyWeight s j = (1 + (2 * s.band j) ^ 2) ^ 3 := by
      unfold nativeCollarEnergyWeight
      rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Real.sq_sqrt (by positivity)]
    simp_rw [hEq]
    exact tubeRatio_subpower_pow (tubeRatio_subpower_add (tubeRatio_subpower_const 1)
      (tubeRatio_subpower_pow (tubeRatio_subpower_mul (tubeRatio_subpower_const 2) hBand) 2)) 3
  have hInv : subpower atTop r (fun j => regularEnergyPreparedFixedAnnulusRate (D j) 6) 0 := by
    apply tubeRatio_subpower_of_paid_le (nativeCollar_sqrt_subpower hBand)
    exact hAnnulus.mono fun j hj => ⟨fixedAnnulusRate_nonneg (D j) 6, hj⟩
  let Q (j : ℕ) := nativeCollarPreparationPrice (D j) s j (H j) (M j)
  have hQ : subpower atTop r Q 0 :=
    tubeRatio_subpower_mul (tubeRatio_subpower_mul
      (tubeRatio_subpower_mul (nativeCollar_sqrt_subpower hH) (tubeRatio_subpower_pow hH 6))
      (tubeRatio_subpower_add (tubeRatio_subpower_const (2 * 4 ^ (6 : ℕ)))
        (tubeRatio_subpower_mul hInv
          (tubeRatio_subpower_mul hWeight (tubeRatio_subpower_mul (tubeRatio_subpower_const 2) hM)))))
      hWeight
  have hQ₀ (j : ℕ) : 0 ≤ Q j := by
    unfold Q nativeCollarPreparationPrice nativeCollarEnergyWeight
    positivity [fixedAnnulusRate_nonneg (D j) 6, (hPos j).1, (hPos j).2.2.2.1]
  let w (j : ℕ) := nativeCollarWidth (D j) s j (H j) (ε j) (α j) (M j)
  have hw : subpower atTop r (fun j => (w j)⁻¹) 0 := by
    let B (j : ℕ) := (8 : ℝ) + 8 * (α j)⁻¹ + (16 * (1 + Q j)) * (ε j)⁻¹
    have hB : subpower atTop r B 0 :=
      tubeRatio_subpower_add
        (tubeRatio_subpower_add (tubeRatio_subpower_const 8)
          (tubeRatio_subpower_mul (tubeRatio_subpower_const 8) hα))
        (tubeRatio_subpower_mul
          (tubeRatio_subpower_mul (tubeRatio_subpower_const 16)
            (tubeRatio_subpower_add (tubeRatio_subpower_const 1) hQ)) hε)
    apply tubeRatio_subpower_of_paid_le hB
    refine Filter.Eventually.of_forall fun j => ?_
    obtain ⟨_, hε₀, hα₀, _, _⟩ := hPos j
    have hQ' := hQ₀ j
    have hw₀ : 0 < w j := by unfold w nativeCollarWidth; positivity
    refine ⟨inv_nonneg.mpr hw₀.le, ?_⟩
    change (min (1 / 8) (min (α j / 8) (ε j / (16 * (1 + Q j)))))⁻¹ ≤ B j
    have hA₀ : 0 ≤ 8 * (α j)⁻¹ := by positivity
    have hE₀ : 0 ≤ (16 * (1 + Q j)) * (ε j)⁻¹ := by positivity
    simp only [B, min_def]
    split_ifs <;> rw [inv_div, div_eq_mul_inv] <;> norm_num <;>
      linarith only [hA₀, hE₀]
  have hBase : subpower atTop r (fun j => nativeCollarActionBase (D j) s j (H j) (M j)) 0 :=
    tubeRatio_subpower_max (tubeRatio_subpower_const 1)
      (tubeRatio_subpower_mul hQ (tubeRatio_subpower_add (tubeRatio_subpower_const 1) hM))
  have hN (m : ℕ) : subpower atTop r
      (fun j => nativeCollarNumeratorPrice (D j) s j (H j) (C j) (M j) m) 0 :=
    tubeRatio_subpower_add
      (tubeRatio_subpower_mul hH (tubeRatio_subpower_mul
        (tubeRatio_subpower_mul (tubeRatio_subpower_const (m ! : ℝ)) hC)
        (tubeRatio_subpower_pow hBase m)))
      (tubeRatio_subpower_mul (tubeRatio_subpower_const ((2 : ℝ) ^ m))
        (tubeRatio_subpower_pow (tubeRatio_subpower_mul (tubeRatio_subpower_const 2)
          (tubeRatio_subpower_max (tubeRatio_subpower_const 1) hM)) 2))
  have hA : subpower atTop r (fun j => nativeCollarApertureBase (S j) (Ca j) (R j)) 0 :=
    tubeRatio_subpower_mul (tubeRatio_subpower_max (tubeRatio_subpower_const 1) hProbe)
      (tubeRatio_subpower_max (tubeRatio_subpower_const 1) (tubeRatio_subpower_mul hCa
        (scheduledTube_ball_volume_subpower R (Filter.Eventually.of_forall fun j => (hPos j).2.2.2.2) hR)))
  have hRecip (m : ℕ) : subpower atTop r
      (fun j => regularHeatScheduledReciprocalPrice (d j) (nativeCollarApertureBase (S j) (Ca j) (R j)) m) 0 :=
    tubeRatio_subpower_mul
      (tubeRatio_subpower_mul (tubeRatio_subpower_const (m ! : ℝ))
        (tubeRatio_subpower_mul (tubeRatio_subpower_const (m ! : ℝ))
          (tubeRatio_subpower_pow (tubeRatio_subpower_max (tubeRatio_subpower_const 1) hd) (m + 1))))
      (tubeRatio_subpower_pow hA m)
  have hRatio (m : ℕ) : subpower atTop r (fun j => regularHeatScheduledQuotientPrice (d j)
      (nativeCollarApertureBase (S j) (Ca j) (R j))
      (nativeCollarNumeratorPrice (D j) s j (H j) (C j) (M j)) m) 0 :=
    tubeRatio_subpower_sum _ fun i _ =>
      tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_const (m.choose i : ℝ)) (hN i))
        (hRecip (m - i))
  have hKernel (i : ℕ) : subpower atTop r
      (fun j => regularHeatScheduled_meshOrderPrice (S j).modes.d (w j) i) 0 :=
    tubeRatio_subpower_pow
      (tubeRatio_subpower_mul (tubeRatio_subpower_mul hw (tubeRatio_subpower_const (regularHeatScheduled_meshKernelOrder i)))
        (tubeRatio_subpower_pow (tubeRatio_subpower_add hRank (tubeRatio_subpower_const 1)) 2)) i
  have hProduct (m : ℕ) : subpower atTop r (fun j =>
      regularHeatCutoffExtensionBound (fun i => Cm j * nativeCollarProbePrice (S j) ^ i)
        (regularHeatScheduledQuotientPrice (d j) (nativeCollarApertureBase (S j) (Ca j) (R j))
          (nativeCollarNumeratorPrice (D j) s j (H j) (C j) (M j))) m) 0 :=
    tubeRatio_subpower_sum _ fun i _ =>
      tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_const (m.choose i : ℝ))
        (tubeRatio_subpower_mul hCm (tubeRatio_subpower_pow hProbe i))) (hRatio (m - i))
  unfold nativeCollarStagePrice regularHeatCutoffExtensionBound
  exact tubeRatio_subpower_sum (Finset.range (m + 1)) fun i _ =>
    tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_const (m.choose i : ℝ))
      (hKernel i)) (hProduct (m - i))

end QG.Scalar.Fields
