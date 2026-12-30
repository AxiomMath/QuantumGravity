import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderRealityProjection
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxAffineCarrier

/-! The bounded cylindrical time equation preserves conjugate-symmetric
Fourier densities. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ComplexConjugate ENNReal Convolution

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private auxModeMultiplier_reality from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxAffineCarrier

local instance realityOperatorMeasureNeg : phaseFrequencyMeasure.IsNegInvariant := by
  constructor
  change ((Measure.count : Measure ℤ).prod (volume : Measure Space3)).map
    (Prod.map Neg.neg Neg.neg) = _
  rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg]
  simp only [Measure.map_neg_eq_self]
  rfl

local instance realityOperatorMeasureAddRight : phaseFrequencyMeasure.IsAddRightInvariant := by
  unfold phaseFrequencyMeasure
  infer_instance

local instance realityOperatorMeasureSFinite : SFinite phaseFrequencyMeasure := by
  unfold phaseFrequencyMeasure
  infer_instance

private theorem cylinderLp_reality_ae {v : CylinderL2}
    (h : ModeConjugateSymmetric (fun l k => v (l,k))) :
    (fun p : PhaseFrequency => v (-p)) =ᵐ[phaseFrequencyMeasure] fun p => conj (v p) := by
  have hv := (Lp.stronglyMeasurable v).measurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hv.comp measurable_neg)
    (Complex.continuous_conj.measurable.comp hv))).mpr
  exact Measure.ae_count_iff.mpr h

private theorem cylinderRealityReflection_comm_mul {m : PhaseFrequency → ℂ}
    (G : CylinderL2 →L[ℂ] CylinderL2)
    (hG : ∀ v, ⇑(G v) =ᵐ[phaseFrequencyMeasure] fun p => m p * v p)
    (hm : ∀ p, m (-p) = conj (m p)) (v : CylinderL2) :
    cylinderRealityReflection (G v) = G (cylinderRealityReflection v) := by
  apply Lp.ext
  filter_upwards [cylinderRealityReflection_ae (G v), hG (cylinderRealityReflection v),
    cylinderRealityReflection_ae v, (Measure.measurePreserving_neg phaseFrequencyMeasure).quasiMeasurePreserving.ae
      (hG v)] with p hl hr hv hg
  change cylinderRealityReflection (G v) p = conj (G v (-p)) at hl
  change G (cylinderRealityReflection v) p = m p * cylinderRealityReflection v p at hr
  change cylinderRealityReflection v p = conj (v (-p)) at hv
  change G v (-p) = m (-p) * v (-p) at hg
  rw [hl, hr, hv, hg, hm, map_mul]
  simp only [starRingEnd_apply, star_star]

private theorem cylinderCutSet_neg_iff (n : ℕ) (p : PhaseFrequency) :
    -p ∈ cylinderCutSet n ↔ p ∈ cylinderCutSet n := by
  rcases p with ⟨l,k⟩
  simp [cylinderCutSet, Metric.mem_closedBall, dist_eq_norm]

/-- The exact cutoff and the reality reflection commute. -/
theorem cylinderRealityReflection_cut (n : ℕ) (v : CylinderL2) :
    cylinderRealityReflection (cylinderCut n v) = cylinderCut n (cylinderRealityReflection v) := by
  classical
  refine cylinderRealityReflection_comm_mul (m := fun p => if p ∈ cylinderCutSet n then 1 else 0)
    (cylinderCut n) (fun w => ?_) (fun p => ?_) v
  · filter_upwards [cylinderCut_ae n w] with p hp
    rw [hp]
    by_cases hc : p ∈ cylinderCutSet n <;> simp [hc]
  · by_cases hc : p ∈ cylinderCutSet n <;> simp [cylinderCutSet_neg_iff, hc]

/-- The exact cutoff lifted derivative also commutes with reflection. -/
theorem cylinderRealityReflection_cutDerivative (Q : ℝ) (n : ℕ) (i : Axis) (v : CylinderL2) :
    cylinderRealityReflection (cylinderCutDerivative Q n i v) =
      cylinderCutDerivative Q n i (cylinderRealityReflection v) := by
  classical
  refine cylinderRealityReflection_comm_mul (m := fun p =>
    if p ∈ cylinderCutSet n then auxModeMultiplier Q i p.1 p.2 else 0)
    (cylinderCutDerivative Q n i) (fun w => ?_) (fun p => ?_) v
  · filter_upwards [cylinderCutDerivative_ae Q n i w] with p hp
    rw [hp]
    by_cases hc : p ∈ cylinderCutSet n <;> simp [hc]
  · by_cases hc : p ∈ cylinderCutSet n
    · simpa only [cylinderCutSet_neg_iff, hc, ite_true, Prod.fst_neg, Prod.snd_neg, starRingEnd_apply]
        using auxModeMultiplier_reality Q i p.1 p.2
    · simp [cylinderCutSet_neg_iff, hc]

/-- A real coefficient acts on the real subspace of the attained Fourier
space, with the actual full cylindrical convolution. -/
theorem cylinderRealityReflection_convolution (A : CylinderL1)
    (hA : (fun p => A (-p)) =ᵐ[phaseFrequencyMeasure] fun p => conj (A p)) (v : CylinderL2) :
    cylinderRealityReflection (cylinderConvolution A v) = cylinderConvolution A (cylinderRealityReflection v) := by
  let J := cylinderRealityReflection
  apply Lp.ext
  filter_upwards [cylinderRealityReflection_ae (cylinderConvolution A v),
    cylinderConvolution_ae A (J v), (Measure.measurePreserving_neg phaseFrequencyMeasure).quasiMeasurePreserving.ae
      (cylinderConvolution_ae A v)] with p hl hr hn
  change J (cylinderConvolution A v) p = conj ((cylinderConvolution A v) (-p)) at hl
  change cylinderConvolution A (J v) p = _ at hr
  change cylinderConvolution A v (-p) = _ at hn
  rw [hl, hr, hn]
  change conj (∫ q, A q * v (-p - q) ∂phaseFrequencyMeasure) =
    ∫ q, A q * J v (p - q) ∂phaseFrequencyMeasure
  have hNeg := integral_neg_eq_self (μ := phaseFrequencyMeasure) (f := fun q => A q * v (-p - q))
  rw [← hNeg, ← integral_conj]
  apply integral_congr_ae
  have hRead := (quasiMeasurePreserving_sub_left_of_right_invariant phaseFrequencyMeasure p).ae
    (cylinderRealityReflection_ae v)
  filter_upwards [hA, hRead] with q ha hv
  change A (-q) = conj (A q) at ha
  change J v (p-q) = conj (v (-(p-q))) at hv
  rw [hv, ha, map_mul, neg_sub, sub_neg_eq_add, neg_add_eq_sub]
  simp only [starRingEnd_apply, star_star]

/-- The exact compressed mass inverse preserves reality when the mass
coefficient is real and the original block is invertible. -/
theorem cylinderTimeBlock_inverse_real (n : ℕ) (A : CylinderL1) (hA : ‖A‖ < 1)
    (hReal : (fun p => A (-p)) =ᵐ[phaseFrequencyMeasure] fun p => conj (A p)) (f : CylinderL2)
    (hf : cylinderRealityReflection f = f) :
    cylinderRealityReflection (Ring.inverse (cylinderTimeBlock n A) (cylinderCut n f)) =
      Ring.inverse (cylinderTimeBlock n A) (cylinderCut n f) := by
  let T := cylinderTimeBlock n A
  let v := Ring.inverse T (cylinderCut n f)
  let J := cylinderRealityReflection
  have hTv : T v = cylinderCut n f := (cylinderTimeBlock_inverse_projected n A hA f).2
  have hComm (w : CylinderL2) : J (T w) = T (J w) := by
    simp only [J, T, cylinderTimeBlock_apply, map_add, cylinderRealityReflection_cut,
      cylinderRealityReflection_convolution A hReal]
  have hTV : T (J v) = T v := by
    rw [← hComm, hTv]
    change cylinderRealityReflection (cylinderCut n f) = _
    rw [cylinderRealityReflection_cut, hf]
  obtain ⟨U,hU⟩ := cylinderTimeBlock_isUnit n A hA
  have hCancel (w : CylinderL2) : (↑U⁻¹ : CylinderL2 →L[ℂ] CylinderL2) (T w) = w := by
    change (↑U⁻¹ : CylinderL2 →L[ℂ] CylinderL2) (cylinderTimeBlock n A w) = w
    rw [← hU]
    exact DFunLike.congr_fun U.inv_mul w
  exact (hCancel (J v)).symm.trans ((congrArg (fun x => (↑U⁻¹ : CylinderL2 →L[ℂ] CylinderL2) x) hTV).trans (hCancel v))

end QG.Scalar.Geometry.AuxiliaryPrice
