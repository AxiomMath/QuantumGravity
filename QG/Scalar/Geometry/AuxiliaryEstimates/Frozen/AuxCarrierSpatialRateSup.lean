import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialCharacteristicRows

/-! The supremum of the ordinary differentiated real cutoff rates on
the full phase cylinder. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private sourceEvalCLM from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout

private theorem norm_cylinderCutReadout_uniform (n : ℕ) (θ : ℝ) (x : Space3) (v : CylinderL2) :
    ‖cylinderCutReadout n 0 θ x v‖ ≤
      |auxFourierNormalization| * ‖cylinderCutToSource 0 n (Or.inl rfl)‖ * ‖v‖ := by
  have hE : ‖sourceEvalCLM 0 0 θ x‖ ≤ |auxFourierNormalization| :=
    LinearMap.mkContinuous_norm_le _ (abs_nonneg _) _
  calc
    _ ≤ ‖sourceEvalCLM 0 0 θ x‖ * ‖cylinderCutToSource 0 n (Or.inl rfl) v‖ :=
      (sourceEvalCLM 0 0 θ x).le_opNorm _
    _ ≤ |auxFourierNormalization| * (‖cylinderCutToSource 0 n (Or.inl rfl)‖ * ‖v‖) :=
      mul_le_mul hE ((cylinderCutToSource 0 n (Or.inl rfl)).le_opNorm _) (norm_nonneg _) (abs_nonneg _)
    _ = _ := by rw [mul_assoc]

private abbrev SpatialProbe := Axis × ReducedRate × (Space3 × ℝ)

private def spatialRateProbe (n : ℕ) (u : CylinderReducedState) (p : SpatialProbe) : ℝ :=
  (cylinderCutReadout n 0 p.2.2.2 p.2.2.1 (cylinderCutDerivative 0 n p.1 (u (.inr p.2.1)))).re

def carrierReachedSpatialRate (n : ℕ) (u : CylinderReducedState) : ℝ :=
  sSup (range fun p : SpatialProbe => |spatialRateProbe n u p|)

private def spatialRateProbePrice (n : ℕ) : ℝ :=
  |auxFourierNormalization| * ‖cylinderCutToSource 0 n (Or.inl rfl)‖ *
    ∑ i : Axis, ‖cylinderCutDerivative 0 n i‖

private theorem spatialRateProbePrice_nonneg (n : ℕ) : 0 ≤ spatialRateProbePrice n := by
  unfold spatialRateProbePrice
  exact mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

private theorem abs_spatialRateProbe_le (n : ℕ) (u : CylinderReducedState) (p : SpatialProbe) :
    |spatialRateProbe n u p| ≤ spatialRateProbePrice n * ‖u‖ := by
  have hD : ‖cylinderCutDerivative 0 n p.1 (u (.inr p.2.1))‖ ≤
      (∑ i : Axis, ‖cylinderCutDerivative 0 n i‖) * ‖u‖ :=
    ((cylinderCutDerivative 0 n p.1).le_opNorm _).trans (mul_le_mul
      (Finset.single_le_sum (fun i _ => norm_nonneg (cylinderCutDerivative 0 n i)) (Finset.mem_univ p.1))
      (norm_le_pi_norm u (.inr p.2.1)) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  exact (Complex.abs_re_le_norm _).trans ((norm_cylinderCutReadout_uniform n _ _ _).trans
    ((mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq (by unfold spatialRateProbePrice; ring)))

private theorem carrierReachedSpatialRate_bddAbove (n : ℕ) (u : CylinderReducedState) :
    BddAbove (range fun p : SpatialProbe => |spatialRateProbe n u p|) := by
  refine ⟨spatialRateProbePrice n * ‖u‖, ?_⟩
  rintro _ ⟨p,rfl⟩
  exact abs_spatialRateProbe_le n u p

theorem abs_cylinderCutReadout_ordinaryRate_le_carrierReachedSpatialRate (n : ℕ)
    (u : CylinderReducedState) (i : Axis) (k : ReducedRate) (x : Space3) (θ : ℝ) :
    |(cylinderCutReadout n 0 θ x (cylinderCutDerivative 0 n i (u (.inr k)))).re| ≤
      carrierReachedSpatialRate n u :=
  le_csSup (carrierReachedSpatialRate_bddAbove n u) (mem_range_self ((i,k,x,θ) : SpatialProbe))

theorem carrierReachedSpatialRate_nonneg (n : ℕ) (u : CylinderReducedState) :
    0 ≤ carrierReachedSpatialRate n u :=
  (abs_nonneg _).trans (abs_cylinderCutReadout_ordinaryRate_le_carrierReachedSpatialRate n u 0 (0,.inr ()) 0 0)

theorem carrierReachedSpatialRate_le (n : ℕ) (u : CylinderReducedState) {B : ℝ}
    (hB : ∀ (i : Axis) (k : ReducedRate) (x : Space3) (θ : ℝ),
      |(cylinderCutReadout n 0 θ x (cylinderCutDerivative 0 n i (u (.inr k)))).re| ≤ B) :
    carrierReachedSpatialRate n u ≤ B := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨⟨i,k,x,θ⟩,rfl⟩
  exact hB i k x θ

theorem continuous_carrierReachedSpatialRate (n : ℕ) : Continuous (carrierReachedSpatialRate n) := by
  let K := spatialRateProbePrice n
  have hK := spatialRateProbePrice_nonneg n
  have hLe (a b : CylinderReducedState) :
      carrierReachedSpatialRate n a ≤ carrierReachedSpatialRate n b + K * ‖a - b‖ := by
    apply carrierReachedSpatialRate_le n a
    intro i k x θ
    let p : SpatialProbe := (i,k,x,θ)
    change |spatialRateProbe n a p| ≤ _
    have hEq : spatialRateProbe n a p = spatialRateProbe n b p + spatialRateProbe n (a - b) p := by
      simp only [spatialRateProbe, Pi.sub_apply, map_sub, Complex.sub_re]
      ring
    rw [hEq]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_cylinderCutReadout_ordinaryRate_le_carrierReachedSpatialRate n b i k x θ)
      (abs_spatialRateProbe_le n (a - b) p))
  have hLip : LipschitzWith ⟨K, hK⟩ (carrierReachedSpatialRate n) :=
    lipschitzWith_iff_norm_sub_le.mpr ?_
  exact hLip.continuous
  intro u v
  change ‖carrierReachedSpatialRate n u - carrierReachedSpatialRate n v‖ ≤ K * ‖u - v‖
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · rw [← norm_sub_rev]
    linarith only [hLe v u]
  · linarith only [hLe u v]

end QG.Scalar.Geometry.AuxiliaryPrice
