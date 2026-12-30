import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTimeBlock

/-! High rescaled Fourier bounds for the actual undivided coefficient
densities, with no loss in the Galerkin cutoff or carrier. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm carrierRescaledNorm_const_mul from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_add_le from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTimeBlock
open private normL1_finite from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout

private theorem carrierRescaledNorm_normalizedCylinderCoefficient (ε : ℝ) (r s : ℕ) (b : HarmonicLp 1) :
    carrierRescaledNorm ε r (fun l ξ => normalizedCylinderCoefficient s b (l,ξ)) =
      ‖(auxFourierNormalization : ℂ)‖ₑ * carrierRescaledNorm ε r (sourceDensity s b) :=
  (eLpNorm_congr_ae ((normalizedCylinderCoefficient_ae s b).mono fun p hp => by
    simp only [cylinderRescaledMode, hp])).trans (carrierRescaledNorm_const_mul ε r _ _)

private theorem carrierRescaledNorm_cylinderL1_add (ε : ℝ) (r : ℕ) (v w : CylinderL1) :
    carrierRescaledNorm ε r (fun l ξ => (v + w : CylinderL1) (l,ξ)) ≤
      carrierRescaledNorm ε r (fun l ξ => v (l,ξ)) + carrierRescaledNorm ε r (fun l ξ => w (l,ξ)) := by
  unfold carrierRescaledNorm
  refine (eLpNorm_congr_ae ((Lp.coeFn_add v w).mono fun p hp => ?_)).le.trans
    (eLpNorm_add_le (by norm_num))
  simp only [cylinderRescaledMode, hp, Pi.add_apply, mul_add]

private theorem carrierRescaledNorm_cylinderL1_smul (ε : ℝ) (r : ℕ) (q : ℂ) (v : CylinderL1) :
    carrierRescaledNorm ε r (fun l ξ => (q • v : CylinderL1) (l,ξ)) =
      ‖q‖ₑ * carrierRescaledNorm ε r (fun l ξ => v (l,ξ)) :=
  (eLpNorm_congr_ae ((Lp.coeFn_smul q v).mono fun p hp => by
    simp only [cylinderRescaledMode, hp, Pi.smul_apply, smul_eq_mul])).trans
      (carrierRescaledNorm_const_mul ε r _ _)

private theorem carrierRescaledNorm_sourceProductCLM_le (ε : ℝ) (r s : ℕ)
    (b d : HarmonicLp 1) (hD : carrierRescaledNorm ε r (sourceDensity s d) < ∞) :
    let R (a : HarmonicLp 1) := carrierRescaledNorm ε r (fun l ξ => normalizedCylinderCoefficient s a (l,ξ))
    R (sourceProductCLM s b d) ≤
      (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^r)) *
        (modeSourceNorm 0 1 (sourceDensity s b) * R d + modeSourceNorm 0 1 (sourceDensity s d) * R b) := by
  intro R
  let B := sourceDensity s b
  let D := sourceDensity s d
  have hMeas := normalizedModeProduct_measurable (sourceDensity_measurable s b) (sourceDensity_measurable s d)
  have hEq := cylinder_ae_of_mode (sourceDensity_measurable s (sourceProductCLM s b d))
    hMeas (sourceDensity_sourceProductCLM s b d)
  have hNorm : carrierRescaledNorm ε r (sourceDensity s (sourceProductCLM s b d)) =
      carrierRescaledNorm ε r (normalizedModeProduct B D) :=
    eLpNorm_congr_ae (hEq.mono fun p hp => by simp only [cylinderRescaledMode, hp, B, D])
  dsimp only [R]
  rw [carrierRescaledNorm_normalizedCylinderCoefficient, hNorm,
    carrierRescaledNorm_normalizedCylinderCoefficient, carrierRescaledNorm_normalizedCylinderCoefficient]
  have hB := (modeSourceNorm_order_mono (Nat.zero_le s) 1 _).trans_lt (normL1_finite s b)
  refine (mul_le_mul_right (carrierRescaledNorm_normalizedModeProduct_le ε r
    (sourceDensity_measurable s b) (sourceDensity_measurable s d) hB hD) _).trans_eq ?_
  change ‖(auxFourierNormalization : ℂ)‖ₑ *
      ((‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^r)) *
        (modeSourceNorm 0 1 B * carrierRescaledNorm ε r D +
          modeSourceNorm 0 1 D * carrierRescaledNorm ε r B)) = _
  ring

set_option maxHeartbeats 1000000 in
/-- The high norm of an actual undivided coefficient is paid by the
already bounded mass and divided tails. The mixed term carries one high
norm and the other factor's unweighted Fourier L¹ norm. -/
theorem carrierRescaledNorm_undividedCoefficientTail_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ)
    (A : ReducedComponent → HarmonicLp 1) (i : ReducedCoefficient) (ε : ℝ) (r : ℕ)
    (hC : carrierRescaledNorm ε r (sourceDensity s (coefficientTail P s A i)) < ∞) :
    let B := (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum A
    let C := coefficientTail P s A i
    let R (a : HarmonicLp 1) := carrierRescaledNorm ε r (fun l ξ => normalizedCylinderCoefficient s a (l,ξ))
    R (undividedCoefficientTail P M s A i) ≤
      (R C + ‖reducedCoefficient c i 0‖ₑ * R B) +
        (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^r)) *
          (modeSourceNorm 0 1 (sourceDensity s B) * R C + modeSourceNorm 0 1 (sourceDensity s C) * R B) := by
  intro B C R
  let q : ℂ := reducedCoefficient c i 0
  let X := normalizedCylinderCoefficient s C
  let Y := normalizedCylinderCoefficient s B
  let Z := normalizedCylinderCoefficient s (sourceProductCLM s B C)
  have hEq : normalizedCylinderCoefficient s (undividedCoefficientTail P M s A i) =
      X + q • Y + Z := by
    change normalizedCylinderCoefficient s (C + q • B + sourceProductCLM s B C) = _
    exact ((normalizedCylinderCoefficient s).map_add _ _).trans (congrArg₂ (· + ·)
      (((normalizedCylinderCoefficient s).map_add _ _).trans
        (congrArg (X + ·) ((normalizedCylinderCoefficient s).map_smul q B))) rfl)
  let S (x : CylinderL1) := carrierRescaledNorm ε r (fun l ξ => x (l,ξ))
  have h : S (X + q • Y + Z) ≤ (S X + S (q • Y)) + S Z :=
    (carrierRescaledNorm_cylinderL1_add ε r (X + q • Y) Z).trans
      (add_le_add (carrierRescaledNorm_cylinderL1_add ε r X (q • Y)) le_rfl)
  have hS : S (q • Y) = ‖reducedCoefficient c i 0‖ₑ * R B := by
    change carrierRescaledNorm ε r (fun l ξ => (q • Y : CylinderL1) (l,ξ)) = _
    rw [carrierRescaledNorm_cylinderL1_smul, ← ofReal_norm, Complex.norm_real, ofReal_norm]
  have hProd := carrierRescaledNorm_sourceProductCLM_le ε r s B C hC
  change S (normalizedCylinderCoefficient s (undividedCoefficientTail P M s A i)) ≤ _
  rw [hEq]
  exact h.trans (add_le_add (le_of_eq (congrArg (S X + ·) hS)) hProd)

end QG.Scalar.Geometry.AuxiliaryPrice
