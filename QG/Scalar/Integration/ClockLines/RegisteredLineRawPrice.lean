import QG.Scalar.Geometry.CalibrationNative.CalibrationFittedSeedNorm
import QG.Scalar.Fields.Energy.Traces.RegularPhysicalCorrection
import QG.Scalar.Integration.Calibration.RegisteredFractionInstallation

/-! Subpower norm of the raw fit on the installed mesh and the auxiliary wide rows. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Fields
open Canonical.BH.FractionSymbol
open Geometry.NativeAntiWickCoherent (MeshSpace)
open Geometry.NativeFractionPairOperator (native_pair_probe_norm_price)
open QG.Scalar.Geometry (fittedTransportedSeed_norm_le)
open private physicalWidePair_normalized_square_sum from QG.Scalar.Fields.Energy.Traces.RegularPhysicalCorrection
open private physical_fit_length_pos from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasPhysicalDiagonal
open private tubeRatio_subpower_const tubeRatio_subpower_add tubeRatio_subpower_mul
  tubeRatio_subpower_pow from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private tubeRatio_subpower_of_paid_le from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio

set_option autoImplicit false

/-- The raw fitted seed has subpower norm. The installed mesh sets the
symbol and rank prices, and the auxiliary wide rows set the pair price
through their physical annulus. -/
theorem lineRaw_price {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
    {a : Canonical.BH.Pair J} (V : RegisteredFractionInstallation a s)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (wide : Plateau) (t : ℕ → ℝ → ℝ) (ht : ∀ j, Measurable (t j))
    (T : ∀ j, Stage s j) (lower : ℕ → ℝ) (hlower : ∀ j, 0 < lower j)
    (hSupp : ∀ j i k p,
      ‖k‖ ∉ Icc (lower j) ((s.band j)^2) → (T j).probe i k p = 0)
    (hAnnulus : subpower atTop r (fun j => (lower j)⁻¹) 0)
    (hProbe : subpower atTop r (fun j => native_pair_probe_norm_price (T j)) 0)
    (A : ∀ j, RegularCutPairAnalysis x.H (Fin (T j).count))
    (hA : ∀ j, RegularCutPairRealizes S c s j wide
      (fun i => dilate (length c (r j)) ((T j).probe i)) (A j))
    (B : ∀ j, MeshSpace (V.stage j).modes → ℝ)
    (hB : ∀ j, ContDiff ℝ 3 (B j)) (hCompact : ∀ j, HasCompactSupport (B j))
    (C₀ C₂ : ℕ → ℝ) (hCost₀ : ∀ j, 0 ≤ C₀ j) (hCost₂ : ∀ j, 0 ≤ C₂ j)
    (h₀ : ∀ j z, ‖B j z‖ ≤ C₀ j)
    (h₂ : ∀ j z, ‖iteratedFDeriv ℝ 2 (B j) z‖ ≤ C₂ j)
    (hC₀ : subpower atTop r C₀ 0) (hC₂ : subpower atTop r C₂ 0) :
    let Bphys (j : ℕ) : MeshSpace (V.stage j).modes → ℝ :=
      fun z => ((length c (r j))^3)⁻¹ * B j z
    let K (j : ℕ) := regularTransportedEnergyFitSeed S
      (registeredAntiWickModes c j (V.stage j).modes) c s j c.hbar c.quantum (t j) (ht j) wide
      (Bphys j) (((hB j).const_smul ((length c (r j))^3)⁻¹).of_le (by norm_num))
      ((hCompact j).mul_left) (A j)
    subpower atTop r (fun j => ‖K j‖) 0 := by
  intro Bphys K
  let M (j : ℕ) := C₀ j + ((V.stage j).modes.d : ℝ) / 2 * C₂ j
  let P (j : ℕ) := (2 * wide.edge j / lower j)^2 * native_pair_probe_norm_price (T j)
  have hM : subpower atTop r M 0 :=
    tubeRatio_subpower_add hC₀
      (tubeRatio_subpower_mul (tubeRatio_subpower_mul V.rank (tubeRatio_subpower_const ((2 : ℝ)⁻¹))) hC₂)
  have hEdge := tubeRatio_subpower_mul (tubeRatio_subpower_const 2) wide.slow
  have hP : subpower atTop r P 0 :=
    tubeRatio_subpower_mul (by simpa only [div_eq_mul_inv] using
      (tubeRatio_subpower_pow (tubeRatio_subpower_mul hEdge hAnnulus) 2)) hProbe
  apply tubeRatio_subpower_of_paid_le (tubeRatio_subpower_add hEdge (tubeRatio_subpower_mul hM hP))
  refine Eventually.of_forall fun j => ⟨norm_nonneg _, ?_⟩
  have hPair := physicalWidePair_normalized_square_sum S c (T j) wide (hlower j) (hSupp j) (hA j)
  have hK := fittedTransportedSeed_norm_le S hF s j (V.stage j).modes wide (A j)
    (t j) (ht j) (B j) (hB j) (hCompact j) (hCost₀ j) (hCost₂ j) (h₀ j) (h₂ j)
  have hj₁ : 1 ≤ r j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hInv : (r j)⁻¹ ^ 2 ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hj₁)) (inv_le_one_of_one_le₀ hj₁)
  have hBnd : C₀ j + (r j)⁻¹^2 * (((V.stage j).modes.d : ℝ) / 2 * C₂ j) ≤ M j := by
    have hDim : 0 ≤ ((V.stage j).modes.d : ℝ) / 2 := by positivity
    exact add_le_add_right (mul_le_of_le_one_left (mul_nonneg hDim (hCost₂ j)) hInv) _
  have hPrice : 0 ≤ M j :=
    add_nonneg (hCost₀ j) (mul_nonneg (by positivity) (hCost₂ j))
  have hAnalysis : 0 ≤ ((length c (r j))^3)⁻¹ * (∑ i, ∑ k, ‖A j i k‖^2) :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg (physical_fit_length_pos c j).le _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact hK.trans (add_le_add_right
    (mul_le_mul hBnd hPair hAnalysis hPrice) _)

end QG.Scalar.Integration.RegisteredClockBlocks
