import QG.Scalar.Integration.Calibration.RegisteredFractionCompression
import QG.Scalar.Integration.Calibration.RegisteredFractionInstallation

/-! The corrected fraction seed on the installed stages before choosing a clock. -/

noncomputable section

open Filter Set
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson
open QG.Canonical.BH (FittedPath)
open QG.Canonical.BH.FractionSymbol
open QG.Scalar.Fields QG.Scalar.Geometry
open NativeAntiWickCoherent NativeHeatCorrection NativePairCoherent
open NativePhysicalHeatMiddle NativeCountPair NativeTranslatedPairFit
open private correctedFractionPair CorrectedFractionPair.middle CorrectedFractionPair.legs
  CorrectedFractionPair.realizes CorrectedFractionPair.correctedMiddle
  CorrectedFractionPair.norm_le CorrectedFractionPair.selfAdjoint
  from QG.Scalar.Integration.Calibration.RegisteredFractionCompression
open private tubeRatio_subpower_add tubeRatio_subpower_mul
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false

/-- Each installed dyad has a common sharp-count pair and corrected middle.
The middle has subpower norm growth and the scaled translated pair is
self-adjoint before applying the outer count windows. -/
theorem lineFraction_seed_of_symbol {c : Constants} (x : Realized c) {s : Schedule} {J : ℝ}
    {a : QG.Canonical.BH.Pair J} (V : RegisteredFractionInstallation a s)
    (B : ∀ j, MeshSpace (V.stage j).modes → ℝ) (D : ℕ → ℕ → ℝ≥0)
    (hTwo : ∀ j, ContDiff ℝ 2 (B j)) (hSupp : ∀ j, HasCompactSupport (B j))
    (hZero : ∀ j w, ‖B j w‖ ≤ D j 0)
    (hSecond : ∀ j w, ‖iteratedFDeriv ℝ 2 (B j) w‖ ≤ D j 2)
    (hSlow : ∀ k, subpower atTop r (fun j => (D j k : ℝ)) 0) :
    ∃ (M : ℕ → Op x.H) (A : ∀ j, RegularCutPairAnalysis x.H (Fin (V.stage j).count)),
      (∀ j,
        CountPairRealizes (NativeAntiWickOperator.sectors x.F) (x.F.number.P (Iic ((r j)^3)))
          (r j) (fun i => dilate (length c (r j)) ((V.stage j).probe i)) (A j)) ∧
      (∀ j (hL : 0 < length c (r j)),
        let P := physicalModes (V.stage j).modes hL
        DS.antiWick ((NativeAntiWickOperator.sectors x.F).fock 1) P
          (fun w => corrected (V.stage j).modes (B j) (r j)⁻¹ ((r j)⁻¹ • label P w))
          (M j)) ∧
      subpower atTop r (fun j => ‖M j‖) 0 ∧
      (∀ j, IsSelfAdjoint (((length c (r j))^3)⁻¹ • fractionPairOperator (M j)
        (spatialTranslation (NativeAntiWickOperator.sectors x.F) c.hbar)
        (spatialTranslation_cont _ _) (A j))) := by
  let pair (j : ℕ) :=
    correctedFractionPair x (V.stage j) (B j) (hTwo j) (hSupp j) (hZero j) (hSecond j)
  refine ⟨fun j => CorrectedFractionPair.middle (pair j), fun j => CorrectedFractionPair.legs (pair j),
    fun j => CorrectedFractionPair.realizes (pair j), fun j => CorrectedFractionPair.correctedMiddle (pair j),
    ?_, fun j => ?_⟩
  · have hGrowth := tubeRatio_subpower_add (hSlow 0) (tubeRatio_subpower_mul V.rank (hSlow 2))
    intro ε hε
    filter_upwards [hGrowth ε hε] with j hj
    have hr : 1 ≤ r j := by
      unfold r
      exact one_le_pow₀ (by norm_num)
    have hInv : (r j)⁻¹ ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans hr))
        (inv_le_one_of_one_le₀ hr) 2
    have hCorrection : (r j)⁻¹ ^ 2 * (((V.stage j).modes.d : ℝ) / 2 * D j 2) ≤
        (V.stage j).modes.d * (D j 2 : ℝ) := calc
      _ ≤ 1 * (((V.stage j).modes.d : ℝ) / 2 * D j 2) :=
        mul_le_mul_of_nonneg_right hInv (by positivity)
      _ ≤ _ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by norm_num))
          (NNReal.coe_nonneg _)
    have hNorm : ‖(CorrectedFractionPair.middle (pair j))‖ ≤
        (D j 0 : ℝ) + (V.stage j).modes.d * (D j 2 : ℝ) :=
      (CorrectedFractionPair.norm_le (pair j)).trans (add_le_add (le_refl _) hCorrection)
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hNorm.trans ((le_abs_self _).trans hj)
  · exact IsSelfAdjoint.smul (isSelfAdjoint_iff.mpr (star_trivial _))
      (CorrectedFractionPair.selfAdjoint (pair j))

/-- Specialize the corrected fraction seed to a fitted-path extension. -/
theorem lineFraction_seed {c : Constants} (x : Realized c) {s : Schedule} {J : ℝ}
    {a : QG.Canonical.BH.Pair J} (V : RegisteredFractionInstallation a s)
    {P : FittedPath s a} (Y : RegisteredFractionExtension P V.stage)
    (hTwo : ∀ j, ContDiff ℝ 2 (Y.symbol j))
    (hSecond : ∀ j w, ‖iteratedFDeriv ℝ 2 (Y.symbol j) w‖ ≤ Y.price j 2) :
    ∃ (M : ℕ → Op x.H) (A : ∀ j, RegularCutPairAnalysis x.H (Fin (V.stage j).count)),
      (∀ j,
        CountPairRealizes (NativeAntiWickOperator.sectors x.F) (x.F.number.P (Iic ((r j)^3)))
          (r j) (fun i => dilate (length c (r j)) ((V.stage j).probe i)) (A j)) ∧
      (∀ j (hL : 0 < length c (r j)),
        let P := physicalModes (V.stage j).modes hL
        DS.antiWick ((NativeAntiWickOperator.sectors x.F).fock 1) P
          (fun w => corrected (V.stage j).modes (Y.symbol j) (r j)⁻¹ ((r j)⁻¹ • label P w))
          (M j)) ∧
      subpower atTop r (fun j => ‖M j‖) 0 ∧
      (∀ j, IsSelfAdjoint (((length c (r j))^3)⁻¹ • fractionPairOperator (M j)
        (spatialTranslation (NativeAntiWickOperator.sectors x.F) c.hbar)
        (spatialTranslation_cont _ _) (A j))) :=
  lineFraction_seed_of_symbol x V Y.symbol Y.price hTwo Y.support
    (fun j w => by simpa only [norm_iteratedFDeriv_zero] using Y.bound j 0 (Nat.zero_le _) w)
    hSecond Y.slow

end QG.Scalar.Integration.RegisteredClockBlocks
