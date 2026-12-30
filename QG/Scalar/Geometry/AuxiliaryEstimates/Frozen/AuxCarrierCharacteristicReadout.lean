import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicDefect
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierLongitudinal
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout

/-! Time differentiation of the actual cutoff readout and the zeroth
order equation in the longitudinal variables. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private sourceEval normL1_finite from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout
open private cutDensity_measurable cutPrice_finite from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes

private def sourceEvalCLM (s : ℕ) (Q θ : ℝ) (x : Space3) : HarmonicLp 1 →L[ℂ] ℂ :=
  (sourceEval s Q θ x).mkContinuous |auxFourierNormalization| fun a => by
    have h := evalMode_enorm_le (s := s) Q θ x
      (fun l => (sourceDensity_measurable s a l).aestronglyMeasurable)
    rw [modeSourceNorm_sourceDensity] at h
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top) h
    change ‖evalMode Q (sourceDensity s a) θ x‖ ≤ _
    simpa only [ENNReal.toReal_mul, toReal_enorm, Complex.norm_real, Real.norm_eq_abs] using h'

/-- Evaluation after the cylindrical projection is continuous in the
cutoff phase-frequency L² space, so it commutes with the time derivative. -/
def cylinderCutReadout (n : ℕ) (Q θ : ℝ) (x : Space3) : CylinderL2 →L[ℂ] ℂ :=
  (sourceEvalCLM 0 Q θ x).comp (cylinderCutToSource 0 n (Or.inl rfl))

theorem cylinderCutReadout_apply (n : ℕ) (Q θ : ℝ) (x : Space3) (v : CylinderL2) :
    cylinderCutReadout n Q θ x v = evalMode Q (fun l k => cylinderCut n v (l,k)) θ x :=
  evalMode_congr_ae Q θ x (cylinderCutToSource_density 0 n (Or.inl rfl) v)

theorem hasDerivAt_cylinderCutReadout (n : ℕ) (Q θ : ℝ) (x : Space3)
    {u : ℝ → CylinderL2} {u' : CylinderL2} {t : ℝ} (h : HasDerivAt u u' t) :
    HasDerivAt (fun τ => (cylinderCutReadout n Q θ x (u τ)).re)
      (cylinderCutReadout n Q θ x u').re t :=
  (Complex.reCLM.comp ((cylinderCutReadout n Q θ x).restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt t h

theorem cylinderCutReadout_cutDerivative (n : ℕ) (Q q θ : ℝ) (x : Space3)
    (i : Axis) (v : CylinderL2) :
    cylinderCutReadout n q θ x (cylinderCutDerivative Q n i v) =
      evalMode q (phaseModeDerivative Q i (fun l k => cylinderCut n v (l,k))) θ x := by
  rw [cylinderCutReadout_apply, cylinderCut_cutDerivative]
  apply evalMode_congr_ae
  intro l
  filter_upwards [cylinder_ae_section (cylinderCutDerivative_ae Q n i v) l,
    cylinder_ae_section (cylinderCut_ae n v) l] with k hD hP
  by_cases hk : (l,k) ∈ cylinderCutSet n
  · rw [Set.indicator_of_mem hk] at hD hP
    simpa only [phaseModeDerivative, hP] using hD
  · rw [Set.indicator_of_notMem hk] at hD hP
    simp only [phaseModeDerivative, hP, mul_zero, hD]

/-- A spatial line derivative of the shifted readout is the lifted
derivative readout from the same cutoff. -/
theorem hasLineDerivAt_cylinderCutReadout (n : ℕ) (Q θ : ℝ) (x : Space3)
    (i : Axis) (v : CylinderL2) :
    HasLineDerivAt ℝ (fun y => (cylinderCutReadout n Q θ y v).re)
      (cylinderCutReadout n Q θ x (cylinderCutDerivative Q n i v)).re x (axis i) := by
  let f (l : ℤ) (k : Space3) := cylinderCut n v (l,k)
  have hf : ∀ l, Measurable (f l) := cutDensity_measurable n v
  have hP := (cutPrice_finite 1 n v).1
  have hI := phaseFrequencyIntegrable_of_modeNorm hf hP
  have hM := phaseFrequency_firstMoment Q hf hP
  have hD := ((contDiff_one_evalMode Q θ hf hI hM).differentiable one_ne_zero x).hasFDerivAt
  have hL := (Complex.reCLM.hasFDerivAt.comp x hD).hasLineDerivAt (v := axis i)
  simp only [ContinuousLinearMap.comp_apply, fderiv_evalMode_apply_axis Q θ x i hf hI hM] at hL
  rw [cylinderCutReadout_cutDerivative]
  simpa only [Function.comp_def, Complex.reCLM_apply, cylinderCutReadout_apply, f] using hL

private theorem evalMode_cylinderL2_add {f g : CylinderL2} (Q θ : ℝ) (x : Space3)
    (hf : modeSourceNorm 0 1 (fun l k => f (l,k)) < ∞)
    (hg : modeSourceNorm 0 1 (fun l k => g (l,k)) < ∞) :
    evalMode Q (fun l k => (f+g : CylinderL2) (l,k)) θ x =
      evalMode Q (fun l k => f (l,k)) θ x + evalMode Q (fun l k => g (l,k)) θ x := by
  rw [evalMode_congr_ae Q θ x (fun l => cylinder_ae_section (Lp.coeFn_add f g) l)]
  exact evalMode_add Q θ x
    (fun l => ((Lp.stronglyMeasurable f).measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (fun l => ((Lp.stronglyMeasurable g).measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable) hf hg

theorem cylinderCutDerivative_commute (Q : ℝ) (n : ℕ) (i j : Axis) (v : CylinderL2) :
    cylinderCutDerivative Q n i (cylinderCutDerivative Q n j v) =
      cylinderCutDerivative Q n j (cylinderCutDerivative Q n i v) := by
  apply Lp.ext
  filter_upwards [cylinderCutDerivative_ae Q n i (cylinderCutDerivative Q n j v),
    cylinderCutDerivative_ae Q n j (cylinderCutDerivative Q n i v),
    cylinderCutDerivative_ae Q n i v, cylinderCutDerivative_ae Q n j v] with p hi hj hvi hvj
  by_cases hp : p ∈ cylinderCutSet n
  · simp only [Set.indicator_of_mem hp] at hi hj hvi hvj
    rw [hi, hj, hvi, hvj, mul_left_comm]
  · simp only [Set.indicator_of_notMem hp] at hi hj
    exact hi.trans hj.symm

/-- The mixed gradients in the longitudinal source are the derivatives
of the same projected configuration, for every compatible cutoff state. -/
theorem sourceRateDerivative_mixed_eq (s n : ℕ) (Q : ℝ) (u : CylinderReducedState)
    (v₀ : ReducedRate → CylinderL2) (z₀ : ReducedComponent → CylinderL2)
    (j : ReducedComponent)
    (hinit : ∀ i : Axis, cylinderCut n (v₀ (i.succ,j)) =
      cylinderCutDerivative Q n i (cylinderCut n (z₀ j)))
    (hflow : ∀ i : Axis, u (.inr (i.succ,j)) =
      cylinderCut n (v₀ (i.succ,j)) + cylinderCutDerivative Q n i (u (.inl j))) (i k : Axis) :
    sourceRateDerivative s n Q u i (k.succ,j) = sourceRateDerivative s n Q u k (i.succ,j) := by
  have hgrad (l : Axis) : u (.inr (l.succ,j)) =
      cylinderCutDerivative Q n l (cylinderCut n (z₀ j) + u (.inl j)) := by
    rw [hflow l, hinit l, map_add]
  apply congrArg (cylinderCutToRate s n)
  exact (congrArg (cylinderCutDerivative Q n i) (hgrad k)).trans
    ((cylinderCutDerivative_commute Q n i k _).trans
      (congrArg (cylinderCutDerivative Q n k) (hgrad i)).symm)

private theorem evalMode_change_carrier (Q q θ : ℝ) (x : Space3) (f : ModeDensity) :
    evalMode Q f (θ + q * x 2 - Q * x 2) x = evalMode q f θ x := by
  simp only [evalMode, auxFourierMode, sub_add_cancel]

/-- The time derivative of the physical velocity readout satisfies the
longitudinal equation with the actual projection and compression error.
The real source formula uses the same cutoff rates as the flow. -/
theorem hasDerivAt_cylinderCompressed_velocity_longitudinal {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    (s n : ℕ) (Q q θ : ℝ) (x : Space3) (a : ReducedComponent → HarmonicLp 1)
    (u : ℝ → CylinderReducedState) (t : ℝ) (j : ReducedComponent)
    (z : ReducedComponent → ℝ) (w : ReducedRate → ℝ) (m : Axis → Index → ℝ)
    (hflow : HasDerivAt (fun τ => u τ (.inr (0,j)))
      (cylinderCompressedField P M s n Q a (u t) (.inr (0,j))) t)
    (ha : P.Fits s (configurationSources s n a (u t)))
    (hM : ‖cylinderMassSource M s (configurationSources s n a (u t))‖ < 1)
    (hz : ∀ i, z ∈ eball (0 : ReducedComponent → ℝ) (P.radius i))
    (hval : ∀ i, evalMode q (sourceDensity s (configurationSources s n a (u t) i)) θ x = (z i : ℂ))
    (hrate : ∀ k, evalMode q (intersectionDensity s (sourceRate s n (u t) k)) θ x = (w k : ℂ))
    (hderiv : ∀ i b, evalMode q (intersectionDensity s
      (sourceRateDerivative s n Q (u t) i (b,j))) θ x = (m i b : ℂ))
    (hcompat : ∀ i : Axis, m 2 i.succ = m i ((2 : Axis).succ)) :
    let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u t) j)
    let e := cylinderCompressedField P M s n Q a (u t) (.inr (0,j)) - f
    HasDerivAt (fun τ => (cylinderCutReadout n q θ x (u τ (.inr (0,j)))).re)
      (reducedLongitudinalVelocityCoeff z * m 2 0 +
        reducedLongitudinalGradientCoeff z * m 2 ((2 : Axis).succ) +
        reducedLongitudinalSource c z j w m + (evalMode q (fun l k => e (l,k)) θ x).re) t := by
  intro f e
  let v := cylinderCompressedField P M s n Q a (u t) (.inr (0,j))
  let F := cylinderReducedAcceleration P s n Q a (u t) j
  have hProj : cylinderCut n v = v :=
    (cylinderTimeBlock_inverse_projected n _ hM (cylinderBeforeDivision P M s n Q a (u t) j)).1
  have hfAE (l : ℤ) : (fun k => f (l,k)) =ᵐ[volume] intersectionDensity s F l :=
    cylinder_ae_section (accelerationToCylinder_ae s F) l
  have hf : modeSourceNorm 0 1 (fun l k => f (l,k)) < ∞ := by
    rw [modeSourceNorm_congr_ae hfAE]
    exact (modeSourceNorm_order_mono (Nat.zero_le s) 1 _).trans_lt (normL1_finite s F.val.1)
  have hv : modeSourceNorm 0 1 (fun l k => v (l,k)) < ∞ := by
    rw [← hProj]
    exact (cutPrice_finite 0 n v).1
  have hFieldEq : v - f = e := rfl
  have hAE (l : ℤ) : (fun k => e (l,k)) =ᵐ[volume]
      ((fun l k => v (l,k)) + (fun l k => (-1 : ℂ) * f (l,k))) l := by
    rw [← hFieldEq]
    filter_upwards [cylinder_ae_section (Lp.coeFn_sub v f) l] with k hk
    simpa only [Pi.sub_apply, Pi.add_apply, neg_one_mul, sub_eq_add_neg] using hk
  have he : modeSourceNorm 0 1 (fun l k => e (l,k)) < ∞ := by
    rw [modeSourceNorm_congr_ae hAE]
    apply (modeSourceNorm_add_le _ le_rfl _ _).trans_lt
    rw [modeSourceNorm_const_mul]
    exact ENNReal.add_lt_top.mpr ⟨hv, ENNReal.mul_lt_top enorm_lt_top hf⟩
  have hsum : e + f = v := sub_add_cancel _ _
  have hreal := eval_cylinderReducedAcceleration P s n Q (θ + q * x 2 - Q * x 2)
    x a (u t) j z w m ha hz
    (by simpa only [evalMode_change_carrier] using hval)
    (by simpa only [evalMode_change_carrier] using hrate)
    (by simpa only [evalMode_change_carrier] using hderiv)
  rw [evalMode_change_carrier] at hreal
  rw [reducedAcceleration_longitudinal c z j w m hcompat] at hreal
  change evalMode q (intersectionDensity s F) θ x = _ at hreal
  apply (hasDerivAt_cylinderCutReadout n q θ x hflow).congr_deriv
  rw [cylinderCutReadout_apply]
  change (evalMode q (fun l k => cylinderCut n v (l,k)) θ x).re = _
  rw [hProj, ← hsum, evalMode_cylinderL2_add q θ x he hf, evalMode_congr_ae q θ x hfAE, hreal]
  simp only [Complex.add_re, Complex.ofReal_re]
  exact add_comm _ _

end QG.Scalar.Geometry.AuxiliaryPrice
