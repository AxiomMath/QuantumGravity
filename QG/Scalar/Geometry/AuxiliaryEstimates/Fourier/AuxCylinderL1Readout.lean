import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality

/-! Continuous physical evaluation of the original L¹ coefficient density. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes

private theorem cylinderL1_readout_measurable (v : CylinderL1) (l : ℤ) :
    Measurable (fun ξ : Space3 => v (l,ξ)) :=
  (Lp.stronglyMeasurable v).measurable.comp (measurable_const.prodMk measurable_id)

private theorem cylinderL1_readout_modeNorm (v : CylinderL1) :
    modeSourceNorm 0 1 (fun l k => v (l,k)) = ‖v‖ₑ :=
  (eLpNorm_cylinderMode_L1_eq _ (cylinderL1_readout_measurable v)).symm.trans (Lp.enorm_def v).symm

/-- Physical Fourier readout of an integrable scalar density at fixed phase and position. -/
def cylinderL1Readout (Q θ : ℝ) (x : Space3) : CylinderL1 →L[ℂ] ℂ := by
  let F (v : CylinderL1) := evalMode Q (fun l ξ => v (l,ξ)) θ x
  let L : CylinderL1 →ₗ[ℂ] ℂ :=
    { toFun := F
      map_add' := fun v w => by
        rw [show F (v+w) = evalMode Q (fun l ξ => (v+w : CylinderL1) (l,ξ)) θ x from rfl,
          evalMode_congr_ae Q θ x (cylinder_ae_section (Lp.coeFn_add v w))]
        exact evalMode_add Q θ x
          (fun l => (cylinderL1_readout_measurable v l).aestronglyMeasurable)
          (fun l => (cylinderL1_readout_measurable w l).aestronglyMeasurable)
          ((cylinderL1_readout_modeNorm v).trans_lt enorm_lt_top)
          ((cylinderL1_readout_modeNorm w).trans_lt enorm_lt_top)
      map_smul' := fun q v => by
        rw [show F (q • v) = evalMode Q (fun l ξ => (q • v : CylinderL1) (l,ξ)) θ x from rfl,
          evalMode_congr_ae Q θ x (cylinder_ae_section (Lp.coeFn_smul q v))]
        exact evalMode_const_mul Q θ x q _ }
  refine L.mkContinuous ‖auxFourierNormalization‖ fun v => ?_
  change ‖evalMode Q (fun l ξ => v (l,ξ)) θ x‖ ≤ _
  have h := evalMode_enorm_le (s := 0) Q θ x
    (fun l => (cylinderL1_readout_measurable v l).aestronglyMeasurable)
  rw [cylinderL1_readout_modeNorm] at h
  simpa only [ENNReal.toReal_mul, toReal_enorm, Complex.norm_real] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top) h

theorem cylinderL1Readout_apply (Q θ : ℝ) (x : Space3) (v : CylinderL1) :
    cylinderL1Readout Q θ x v = evalMode Q (fun l ξ => v (l,ξ)) θ x := rfl

theorem cylinderL1Readout_norm_le (Q θ : ℝ) (x : Space3) (v : CylinderL1) :
    ‖cylinderL1Readout Q θ x v‖ ≤ ‖auxFourierNormalization‖ * ‖v‖ := by
  rw [cylinderL1Readout_apply]
  have h := evalMode_enorm_le (s := 0) Q θ x
    (fun l => (cylinderL1_readout_measurable v l).aestronglyMeasurable)
  rw [cylinderL1_readout_modeNorm] at h
  simpa only [ENNReal.toReal_mul, toReal_enorm, Complex.norm_real] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top) h

/-- Derivative of a density in L¹ commutes with its fixed pointwise readout. -/
theorem hasDerivAt_cylinderL1Readout (Q θ : ℝ) (x : Space3)
    {f : ℝ → CylinderL1} {f' : CylinderL1} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ => (cylinderL1Readout Q θ x (f τ)).re) (cylinderL1Readout Q θ x f').re t :=
  (Complex.reCLM.comp ((cylinderL1Readout Q θ x).restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt t hf

/-- Changing from a lifted section to a fixed phase uses the same density. -/
theorem cylinderL1Readout_unshift (Q θ : ℝ) (x : Space3) (a : CylinderL1) :
    cylinderL1Readout 0 θ x a = cylinderL1Readout Q (θ - Q * x 2) x a := by
  simp only [cylinderL1Readout_apply, evalMode, auxFourierMode, zero_mul, add_zero, sub_add_cancel]

/-- Spatial differentiation reads the corresponding original frequency
multiplier whenever the original density has a first spatial moment. -/
theorem hasLineDerivAt_cylinderL1Readout (Q θ : ℝ) (x : Space3) (i : Axis) (a da : CylinderL1)
    (h₁ : modeSourceNorm 1 1 (fun l ξ => a (l,ξ)) < ∞)
    (hda : ⇑da =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i a) :
    HasLineDerivAt ℝ (fun y => (cylinderL1Readout Q θ y a).re) (cylinderL1Readout Q θ x da).re
      x (axis i) := by
  have hm := cylinderL1_readout_measurable a
  have hI := phaseFrequencyIntegrable_of_modeNorm hm h₁
  have hM := phaseFrequency_firstMoment Q hm h₁
  have hD := ((contDiff_one_evalMode Q θ hm hI hM).differentiable one_ne_zero x).hasFDerivAt
  have hL := (Complex.reCLM.hasFDerivAt.comp x hD).hasLineDerivAt (v := axis i)
  simp only [ContinuousLinearMap.comp_apply, fderiv_evalMode_apply_axis Q θ x i hm hI hM] at hL
  have hRead : evalMode Q (fun l ξ => da (l,ξ)) θ x =
      evalMode Q (phaseModeDerivative Q i (fun l ξ => a (l,ξ))) θ x :=
    evalMode_congr_ae Q θ x (cylinder_ae_section hda)
  simpa only [Function.comp_def, Complex.reCLM_apply, cylinderL1Readout_apply, hRead] using hL

private local instance cylinderL1ReadoutNegInvariant : phaseFrequencyMeasure.IsNegInvariant := by
  constructor
  change ((Measure.count : Measure ℤ).prod (volume : Measure Space3)).map
    (Prod.map Neg.neg Neg.neg) = _
  rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg]
  simp only [Measure.map_neg_eq_self]
  rfl

private def cylinderL1Reflect : CylinderL1 →L[ℝ] CylinderL1 :=
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 1 phaseFrequencyMeasure).comp
    (Lp.compMeasurePreservingₗᵢ ℝ Neg.neg (Measure.measurePreserving_neg phaseFrequencyMeasure)).toContinuousLinearMap

private theorem cylinderL1Reflect_ae (v : CylinderL1) :
    ⇑(cylinderL1Reflect v) =ᵐ[phaseFrequencyMeasure] fun p => star (v (-p)) := by
  let hm := Measure.measurePreserving_neg phaseFrequencyMeasure
  let g := Lp.compMeasurePreserving Neg.neg hm v
  exact (ContinuousLinearMap.coeFn_compLpL (Complex.conjCLE : ℂ →L[ℝ] ℂ) g).trans
    ((Lp.coeFn_compMeasurePreserving v hm).mono fun p hp => by
      change g p = v (-p) at hp
      change star (g p) = star (v (-p))
      rw [hp])

theorem cylinderL1_conjugateSymmetric_ae (v : CylinderL1)
    (h : ModeConjugateSymmetric (fun l ξ => v (l,ξ))) :
    (fun p : PhaseFrequency => v (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (v p) :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    ((Lp.stronglyMeasurable v).measurable.comp measurable_neg)
    (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable v).measurable))).mpr
    (Measure.ae_count_iff.mpr h)

private theorem cylinderL1Reflect_eq_iff (v : CylinderL1) :
    cylinderL1Reflect v = v ↔ ModeConjugateSymmetric (fun l ξ => v (l,ξ)) := by
  constructor
  · intro h l
    have hAE := cylinderL1Reflect_ae v
    rw [h] at hAE
    exact (cylinder_ae_section hAE l).mono fun k hk => by
      change v (l,k) = star (v (-l,-k)) at hk
      change v (-l,-k) = star (v (l,k))
      rw [hk, star_star]
  · intro h
    apply Lp.ext
    refine (cylinderL1Reflect_ae v).trans ((cylinderL1_conjugateSymmetric_ae v h).mono fun p hp => ?_)
    change v (-p) = star (v p) at hp
    change star (v (-p)) = v p
    rw [hp, star_star]

/-- Differentiation in L¹ preserves the real Fourier constraint. -/
theorem cylinderL1_deriv_conjugateSymmetric {a : ℝ → CylinderL1} {da : CylinderL1} {t : ℝ}
    (hd : HasDerivAt a da t)
    (ha : ∀ᶠ τ in 𝓝 t, ModeConjugateSymmetric (fun l ξ => a τ (l,ξ))) :
    ModeConjugateSymmetric (fun l ξ => da (l,ξ)) := by
  apply (cylinderL1Reflect_eq_iff da).mp
  exact (cylinderL1Reflect.hasFDerivAt.comp_hasDerivAt t hd).unique
    (hd.congr_of_eventuallyEq (ha.mono fun τ h => (cylinderL1Reflect_eq_iff _).mpr h))

end QG.Scalar.Geometry.AuxiliaryPrice
