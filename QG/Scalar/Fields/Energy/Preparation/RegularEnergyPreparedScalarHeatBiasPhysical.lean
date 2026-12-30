import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingBias
import QG.Scalar.Geometry.CalibrationNative.NativeAperture
import QG.Scalar.Geometry.CalibrationNative.NativePhysicalHeatMiddle

/-! The physical spatial integration of the prepared symbol uses the
isometric dilation of the same probes and mesh and its Lebesgue Jacobian. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel BH Boson QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry.NativeAntiWickCoherent
open QG.Scalar.Geometry.NativePhysicalHeatMiddle
open private pair_scalar from QG.Scalar.Geometry.CalibrationNative.NativeAperture
open private dilate_translate_native from QG.Scalar.Geometry.CalibrationNative.NativePairCoherent

private theorem regularPhysicalEnergyFit_pair {L : ℝ} (hL : 0 < L) (y : Space3)
    (p z : Amp) :
    pairAmp (dilate L p) (DS.translate (L • y) (dilate L z)) = pairAmp p (DS.translate y z) := by
  rw [← dilate_translate_native, dilate_pair hL]

/-- Native translated coefficients coincide with physical ones at the
corresponding spatial point, for the actual dilated mesh. -/
theorem regularPhysicalEnergyFit_label {L : ℝ} (hL : 0 < L) (P : DS.Modes) (y : Space3)
    (z : Amp) :
    label (physicalModes P hL) (DS.translate (L • y) (dilate L z)) =
      label P (DS.translate y z) := by
  simpa only [inv_one, one_smul] using
    physical_label P hL (r := 1) one_ne_zero z y

/-- The dilated probes give the native stage's exterior power at the
same translated point. -/
theorem regularPhysicalEnergyFit_probePower {s : Schedule} {j : ℕ} (S : Stage s j)
    {L : ℝ} (hL : 0 < L) (y : Space3) (z : Amp) :
    regularEnergyProbePower (fun i => dilate L (S.probe i))
        (DS.translate (L • y) (dilate L z)) =
      probePower S.probe (DS.translate y z) := by
  unfold regularEnergyProbePower probePower
  apply Finset.sum_congr rfl
  intro i _
  rw [regularPhysicalEnergyFit_pair hL, pair_scalar (S.probes i).2]

/-- The reciprocal Jacobian in the physical symbol gives exactly the
native Lebesgue integral on the same stage and amplitude. -/
theorem regularPhysicalEnergyFit_integral {s : Schedule} {j : ℕ} (S : Stage s j)
    {L : ℝ} (hL : 0 < L) (B : MeshSpace S.modes → ℝ) (z : Amp) :
    (∫ y : Space3, regularEnergyProbePower (fun i => dilate L (S.probe i))
        (DS.translate y (dilate L z)) ^ 2 *
        ((L ^ 3)⁻¹ * B (label (physicalModes S.modes hL)
          (DS.translate y (dilate L z))))) =
      ∫ y : Space3, probePower S.probe (DS.translate y z) ^ 2 *
        B (label S.modes (DS.translate y z)) := by
  let N (y : Space3) := probePower S.probe (DS.translate y z) ^ 2 *
    B (label S.modes (DS.translate y z))
  have hPoint (y : Space3) :
      regularEnergyProbePower (fun i => dilate L (S.probe i))
          (DS.translate y (dilate L z)) ^ 2 *
          ((L ^ 3)⁻¹ * B (label (physicalModes S.modes hL)
            (DS.translate y (dilate L z)))) = (L ^ 3)⁻¹ * N (L⁻¹ • y) := by
    have hy : L • (L⁻¹ • y) = y := by
      rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    have hPower := regularPhysicalEnergyFit_probePower S hL (L⁻¹ • y) z
    have hLabel := regularPhysicalEnergyFit_label hL S.modes (L⁻¹ • y) z
    rw [hy] at hPower hLabel
    rw [hPower, hLabel]
    dsimp [N]
    ring
  simp_rw [hPoint]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume N hL.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 3 hL.ne'), one_mul]

/-- The physical removal annulus pulls back exactly to the corresponding
native norm interval at the installed length. -/
theorem regularPhysicalEnergyFit_removalAnnulus (c : Constants) (s : Schedule) (j : ℕ)
    (lower : ℝ) (k : Space3) :
    k ∈ regularRemovalAnnulus c s j lower ↔
      ‖length c (r j) • k‖ ∈ Set.Icc lower ((s.band j) ^ 2) := by
  have hr : 0 < r j := by unfold r; positivity
  have hL : 0 < length c (r j) :=
    mul_pos hr (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
  have hNorm : ‖length c (r j) • k‖ = r j * frequency c k := by
    rw [norm_smul, Real.norm_of_nonneg hL.le]
    unfold length frequency
    ring
  change (lower / r j ≤ frequency c k ∧ r j * frequency c k ≤ (s.band j) ^ 2) ↔ _
  rw [hNorm, Set.mem_Icc, div_le_iff₀ hr, mul_comm (frequency c k) (r j)]

end QG.Scalar.Fields
