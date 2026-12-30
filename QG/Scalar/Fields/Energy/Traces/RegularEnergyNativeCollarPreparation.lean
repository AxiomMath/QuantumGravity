import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarEnergy
import QG.Scalar.Fields.Energy.Traces.RegularEnergySignedLocalPreparation

/-! Discrepancy in the prepared chart under a native energy perturbation. -/

noncomputable section

open Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.RegularFlow QG.Canonical.BH.FractionSymbol
  QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet NativeAperture NativeCoefficientPlacedCover
open ScalarModel.BH (Schedule units)
open private compactScale_pos compactScale_fourier_loss
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh
open private regularEnergy_translate_sub
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsTranslation
open private fixedAnnulusRate_nonneg
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsEnergyMargin
open private dilatedEnergy_sub from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {s : Schedule} {j : ℕ}

def nativeCollarEnergyWeight (s : Schedule) (j : ℕ) : ℝ :=
  Real.sqrt (1 + (2 * s.band j) ^ 2) ^ (6 : ℕ)

def nativeCollarPreparationPrice {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (s : Schedule) (j : ℕ) (H M : ℝ) : ℝ :=
  (Real.sqrt H * H ^ (6 : ℕ)) *
    (2 * 4 ^ (6 : ℕ) + regularEnergyPreparedFixedAnnulusRate D 6 *
      (nativeCollarEnergyWeight s j * (2 * M))) * nativeCollarEnergyWeight s j

/-- Uniform in the recentering and in the whole compact dilation interval.
The metric in the input slots is exactly the native weighted Lebesgue metric,
with no inverse power of the bottom retained mesh frequency. -/
theorem nativeCollar_preparation_difference (S : Stage s j) {lo hi H L M : ℝ}
    (D : RegularEnergyAnnularCubic units lo hi) (hlo : 0 < lo) (hH : 1 ≤ H)
    (hL : L⁻¹ ∈ Icc H⁻¹ H) (x : Space3) (p q : Coeff S)
    (hp : ‖nativeCollarEnergyCoordinates S p‖ ≤ M)
    (hq : ‖nativeCollarEnergyCoordinates S q‖ ≤ M) :
    let y := nativeCollarPrepared S D L x
    X 6 (y p - y q) ∧
      xNorm 6 (y p - y q) ≤ nativeCollarPreparationPrice D s j H M *
        ‖nativeCollarEnergyCoordinates S p - nativeCollarEnergyCoordinates S q‖ := by
  intro y
  let Y (p : Coeff S) :=
    regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D) (amplitude S p)
  have hSub : amplitude S (p - q) = amplitude S p - amplitude S q := by
    simp only [NativeAperture.amplitude, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  obtain ⟨hpX, hpNorm⟩ := nativeCollar_mesh_energy_le S p 6
  obtain ⟨hqX, hqNorm⟩ := nativeCollar_mesh_energy_le S q 6
  have hpq := (nativeCollar_mesh_energy_le S (p - q) 6).2
  rw [← nativeCollarEnergyCoordinates_norm, hSub, map_sub] at hpq
  rw [← nativeCollarEnergyCoordinates_norm] at hpNorm hqNorm
  have hWeight : 0 ≤ nativeCollarEnergyWeight s j := by unfold nativeCollarEnergyWeight; positivity
  have hRate := fixedAnnulusRate_nonneg D 6
  obtain ⟨hX, hDiff⟩ := signedLocal_prepared_difference_le S D hlo
    (L := 1) (by norm_num) (amplitude_valid S p) (amplitude_valid S q) hpX hqX
  have hOne (v : Amp) : dilatedEnergy 1 v = v := by
    funext k i
    simp [dilatedEnergy]
  simp only [hOne] at hX hDiff
  change X 6 (Y p - Y q) at hX
  have hL₀ := compactScale_pos hH hL
  obtain ⟨hDilateX, hDilate⟩ := dilatedEnergy_X_of_pos hL₀ hX
  have hEq : y p - y q =
      DS.translate (-(L⁻¹ • x)) (dilatedEnergy L⁻¹ (Y p - Y q)) := by
    dsimp only [y, nativeCollarPrepared, Y]
    rw [← regularEnergy_translate_sub, ← dilatedEnergy_sub]
  rw [hEq, xNorm_translate]
  refine ⟨X_translate hDilateX _, hDilate.trans ?_⟩
  have hSum : xNorm 6 (toEnergy units (amplitude S p)) + xNorm 6 (toEnergy units (amplitude S q)) ≤
      nativeCollarEnergyWeight s j * (2 * M) := calc
    _ ≤ nativeCollarEnergyWeight s j * M + nativeCollarEnergyWeight s j * M :=
      add_le_add (hpNorm.trans (mul_le_mul_of_nonneg_left hp hWeight))
        (hqNorm.trans (mul_le_mul_of_nonneg_left hq hWeight))
    _ = _ := by ring
  have hInner :
      xNorm 6 (Y p - Y q) ≤ (2 * 4 ^ (6 : ℕ) + regularEnergyPreparedFixedAnnulusRate D 6 *
        (nativeCollarEnergyWeight s j * (2 * M))) *
        (nativeCollarEnergyWeight s j *
          ‖nativeCollarEnergyCoordinates S p - nativeCollarEnergyCoordinates S q‖) :=
    hDiff.trans (mul_le_mul
      (add_le_add_right (mul_le_mul_of_nonneg_left hSum hRate) _) hpq (xNorm_nonneg _ _)
      (by positivity [le_trans (norm_nonneg _) hp]))
  exact (mul_le_mul (compactScale_fourier_loss hH hL 6) hInner (xNorm_nonneg _ _)
    (by positivity [zero_le_one.trans hH])).trans_eq (by unfold nativeCollarPreparationPrice; ring)

end QG.Scalar.Fields
