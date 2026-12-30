import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderDivergence
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality

/-! Real-valued cylindrical states form a closed projected subspace of
the complex Fourier L² space. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

local instance realityProjectionMeasureNeg : phaseFrequencyMeasure.IsNegInvariant := by
  constructor
  change ((Measure.count : Measure ℤ).prod (volume : Measure Space3)).map
    (Prod.map Neg.neg Neg.neg) = _
  rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg]
  simp only [Measure.map_neg_eq_self]
  rfl
local instance realityProjectionExponentTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Conjugation with reflection of both Fourier coordinates. -/
def cylinderRealityReflection : CylinderL2 →L[ℝ] CylinderL2 :=
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 phaseFrequencyMeasure).comp
    (Lp.compMeasurePreservingₗᵢ ℝ Neg.neg (Measure.measurePreserving_neg phaseFrequencyMeasure)).toContinuousLinearMap

theorem cylinderRealityReflection_ae (v : CylinderL2) :
    ⇑(cylinderRealityReflection v) =ᵐ[phaseFrequencyMeasure] fun p => star (v (-p)) := by
  let hm := Measure.measurePreserving_neg phaseFrequencyMeasure
  let g := Lp.compMeasurePreserving Neg.neg hm v
  exact (ContinuousLinearMap.coeFn_compLpL (Complex.conjCLE : ℂ →L[ℝ] ℂ) g).trans
    ((Lp.coeFn_compMeasurePreserving v hm).mono fun p hp => by
      change g p = v (-p) at hp
      change star (g p) = star (v (-p))
      rw [hp])

theorem cylinderRealityReflection_involutive : Function.Involutive cylinderRealityReflection := by
  intro v
  apply Lp.ext
  refine (cylinderRealityReflection_ae _).trans ?_
  exact (((Measure.measurePreserving_neg phaseFrequencyMeasure).quasiMeasurePreserving.ae
    (cylinderRealityReflection_ae v)).mono fun p hp => by
      change cylinderRealityReflection v (-p) = star (v (-(-p))) at hp
      change star (cylinderRealityReflection v (-p)) = v p
      rw [hp, neg_neg, star_star])

/-- Reality in Fourier variables is the fixed-point condition for the
conjugate reflection on L². -/
theorem cylinderRealityReflection_eq_iff (v : CylinderL2) :
    cylinderRealityReflection v = v ↔ ModeConjugateSymmetric (fun l k => v (l,k)) := by
  constructor
  · intro h l
    have hAE := cylinderRealityReflection_ae v
    rw [h] at hAE
    exact (cylinder_ae_section hAE l).mono fun k hk => by
      change v (l,k) = star (v (-l,-k)) at hk
      change v (-l,-k) = star (v (l,k))
      rw [hk, star_star]
  · intro h
    apply Lp.ext
    refine (cylinderRealityReflection_ae v).trans ?_
    have hAE : (fun p : PhaseFrequency => v (-p)) =ᵐ[phaseFrequencyMeasure] (fun p => star (v p)) := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
        ((Lp.stronglyMeasurable v).measurable.comp measurable_neg)
        (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable v).measurable))).mpr
      exact Measure.ae_count_iff.mpr h
    exact hAE.mono fun p hp => by
      change v (-p) = star (v p) at hp
      change star (v (-p)) = v p
      rw [hp, star_star]

/-- The bounded projection onto real cylindrical readouts. -/
def cylinderRealityProjection : CylinderL2 →L[ℝ] CylinderL2 :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ CylinderL2 + cylinderRealityReflection)

theorem cylinderRealityProjection_reality (v : CylinderL2) :
    cylinderRealityReflection (cylinderRealityProjection v) = cylinderRealityProjection v := by
  change cylinderRealityReflection ((1/2 : ℝ) • (v + cylinderRealityReflection v)) =
    (1/2 : ℝ) • (v + cylinderRealityReflection v)
  rw [map_smul, map_add, cylinderRealityReflection_involutive, add_comm]

theorem cylinderRealityProjection_eq_iff (v : CylinderL2) :
    cylinderRealityProjection v = v ↔ ModeConjugateSymmetric (fun l k => v (l,k)) := by
  rw [← cylinderRealityReflection_eq_iff]
  constructor
  · intro h
    exact h ▸ cylinderRealityProjection_reality v
  · intro h
    change (1/2 : ℝ) • (v + cylinderRealityReflection v) = v
    rw [h, ← two_smul ℝ, smul_smul]
    norm_num

end QG.Scalar.Geometry.AuxiliaryPrice
