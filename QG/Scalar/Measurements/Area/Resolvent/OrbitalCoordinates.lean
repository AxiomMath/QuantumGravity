import QG.Scalar.Measurements.Area.Resolvent.OrbitalCayley

/-! Positive physical momentum in a logarithmic coordinate, with the
Jacobian and the factor two of the marked inverse. -/

noncomputable section

open Filter Function MeasureTheory Set QG.Scalar.Laboratory
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Area.Resolvent

open private halfWeight from QG.Scalar.Measurements.Area.Resolvent.OrbitalCayley

local instance : SigmaFinite areaRadialMeasure :=
  SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe measurableSet_Ioi]
    infer_instance)

private def logMomentum (a : ℝ) (ha : 0 < a) : ℝ ≃ᵐ Ioi (0 : ℝ) where
  toFun u := ⟨Real.exp u / a, div_pos (Real.exp_pos _) ha⟩
  invFun p := Real.log (a*p.val)
  left_inv u := by
    change Real.log (a * (Real.exp u/a)) = u
    rw [mul_div_cancel₀ _ ha.ne', Real.log_exp]
  right_inv p := by
    apply Subtype.ext
    change Real.exp (Real.log (a*p.val)) / a = p.val
    rw [Real.exp_log (mul_pos ha p.property), mul_comm, mul_div_cancel_right₀ _ ha.ne']
  measurable_toFun := (Real.measurable_exp.div_const a).subtype_mk
  measurable_invFun := Real.measurable_log.comp (measurable_const.mul measurable_subtype_coe)

private def expDensity (a u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp u/a)

private theorem expDensity_measurable (a : ℝ) : Measurable (expDensity a) :=
  (Real.measurable_exp.div_const a).ennreal_ofReal

private theorem logMomentum_measurePreserving (a : ℝ) (ha : 0 < a) :
    MeasurePreserving (logMomentum a ha) (volume.withDensity (expDensity a)) areaRadialMeasure := by
  let e := logMomentum a ha
  let E (u : ℝ) := Real.exp u/a
  refine ⟨e.measurable, ?_⟩
  ext s hs
  have hS : MeasurableSet (e ⁻¹' s) := e.measurable hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ hS]
  have hi : E '' (e ⁻¹' s) = Subtype.val '' s := by
    rw [show E = Subtype.val ∘ e from rfl, image_comp, e.image_preimage]
  have he : Injective E := fun x y he =>
    Real.exp_injective ((div_left_inj' ha.ne').1 he)
  have hd (u : ℝ) : HasDerivAt E (E u) u := (Real.hasDerivAt_exp u).div_const a
  have h := lintegral_image_eq_lintegral_abs_deriv_mul hS
    (fun u _ => (hd u).hasDerivWithinAt) he.injOn (fun _ => 1)
  rw [hi, setLIntegral_one] at h
  change _ = Measure.comap Subtype.val volume s
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun t ht => (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image.mpr ht) _ hs]
  rw [h]
  apply lintegral_congr
  intro u
  rw [mul_one, abs_of_pos (div_pos (Real.exp_pos _) ha)]
  rfl

private theorem logMomentum_qmp (a : ℝ) (ha : 0 < a) :
    Measure.QuasiMeasurePreserving (logMomentum a ha) volume areaRadialMeasure := by
  have h := logMomentum_measurePreserving a ha
  have hac : (volume : Measure ℝ) ≪ volume.withDensity (expDensity a) :=
    withDensity_absolutelyContinuous' (expDensity_measurable a).aemeasurable
      (ae_of_all _ fun u => (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) ha)).ne')
  exact ⟨h.measurable, (hac.map h.measurable).trans h.map_eq.absolutelyContinuous⟩

private theorem logMomentum_symm_qmp (a : ℝ) (ha : 0 < a) :
    Measure.QuasiMeasurePreserving (logMomentum a ha).symm areaRadialMeasure volume := by
  have h := MeasurePreserving.symm (logMomentum a ha) (logMomentum_measurePreserving a ha)
  exact ⟨h.measurable, h.map_eq.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)⟩

private def logMomentumRep (a : ℝ) (ha : 0 < a) (f : Ioi (0 : ℝ) → ℂ) (u : ℝ) : ℂ :=
  (Real.sqrt (Real.exp u/a) : ℂ) * f (logMomentum a ha u)

private theorem logMomentum_sq (a : ℝ) (ha : 0 < a) (f : Ioi (0 : ℝ) → ℂ) (u : ℝ) :
    ‖logMomentumRep a ha f u‖^2 = (Real.exp u/a) * ‖f (logMomentum a ha u)‖^2 := by
  rw [logMomentumRep, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg
    (Real.sqrt_nonneg _), Real.sq_sqrt (div_pos (Real.exp_pos _) ha).le]

private theorem logMomentum_memLp_iff (a : ℝ) (ha : 0 < a) {f : Ioi (0 : ℝ) → ℂ}
    (hf : AEStronglyMeasurable f areaRadialMeasure) :
    MemLp (logMomentumRep a ha f) 2 volume ↔ MemLp f 2 areaRadialMeasure := by
  have hRep : AEStronglyMeasurable (logMomentumRep a ha f) volume :=
    ((by fun_prop : Continuous fun u : ℝ => (Real.sqrt (Real.exp u/a) : ℂ)).aestronglyMeasurable).mul
      (hf.comp_quasiMeasurePreserving (logMomentum_qmp a ha))
  rw [memLp_two_iff_integrable_sq_norm hRep, memLp_two_iff_integrable_sq_norm hf,
    ← (logMomentum_measurePreserving a ha).integrable_comp_emb (logMomentum a ha).measurableEmbedding,
    integrable_withDensity_iff_integrable_smul' (expDensity_measurable a) (by simp [expDensity])]
  simp_rw [logMomentum_sq, expDensity, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le ha.le),
    smul_eq_mul, Function.comp_def]

private theorem lp_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖^2 = ∫ p, ‖f p‖^2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def]
  have he : (fun p => ⟪hf.toLp f p, hf.toLp f p⟫_ℂ) =ᵐ[μ]
      (fun p => ((‖f p‖^2 : ℝ) : ℂ)) := by
    filter_upwards [hf.coeFn_toLp] with p hp
    rw [hp, inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow _ _).symm
  rw [integral_congr_ae he, integral_complex_ofReal]
  rfl

private def logMomentumMap (a : ℝ) (ha : 0 < a) (f : AreaRadialLp) : LogFrequencyL2 :=
  ((logMomentum_memLp_iff a ha (Lp.aestronglyMeasurable f)).2 (Lp.memLp f)).toLp _

theorem logMomentumMap_ae (a : ℝ) (ha : 0 < a) (f : AreaRadialLp) :
    (logMomentumMap a ha f : ℝ → ℂ) =ᵐ[volume] logMomentumRep a ha f :=
  MemLp.coeFn_toLp _

/-- The unitary positive radial coordinate with the square-root Jacobian. -/
def radialLogEquiv (a : ℝ) (ha : 0 < a) : AreaRadialLp ≃ₗᵢ[ℂ] LogFrequencyL2 := by
  let e := logMomentum a ha
  let A : AreaRadialLp →ₗᵢ[ℂ] LogFrequencyL2 :=
    { toFun := logMomentumMap a ha
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [logMomentumMap_ae a ha (f+g), logMomentumMap_ae a ha f,
          logMomentumMap_ae a ha g, Lp.coeFn_add (logMomentumMap a ha f) (logMomentumMap a ha g),
          (logMomentum_qmp a ha).ae_eq_comp (Lp.coeFn_add f g)] with u h₁ h₂ h₃ h₄ h₅
        change (logMomentumMap a ha (f+g)) u = (logMomentumMap a ha f + logMomentumMap a ha g) u
        rw [h₁,h₄,Pi.add_apply,h₂,h₃,logMomentumRep,logMomentumRep,logMomentumRep]
        change (f+g) (e u) = f (e u) + g (e u) at h₅
        rw [h₅,mul_add]
      map_smul' := by
        intro r f
        apply Lp.ext
        filter_upwards [logMomentumMap_ae a ha (r • f), logMomentumMap_ae a ha f,
          Lp.coeFn_smul r (logMomentumMap a ha f),
          (logMomentum_qmp a ha).ae_eq_comp (Lp.coeFn_smul r f)] with u h₁ h₂ h₃ h₄
        change logMomentumMap a ha (r • f) u = (r • logMomentumMap a ha f) u
        rw [h₁,h₃,Pi.smul_apply,h₂,logMomentumRep,logMomentumRep]
        change (r • f) (e u) = r * f (e u) at h₄
        rw [h₄,smul_eq_mul,mul_left_comm]
      norm_map' := by
        intro f
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        change ‖logMomentumMap a ha f‖^2 = ‖f‖^2
        rw [logMomentumMap, lp_norm_sq]
        have hf := lp_norm_sq (Lp.memLp f)
        rw [Lp.toLp_coeFn] at hf
        rw [hf]
        simp_rw [logMomentum_sq]
        rw [← (logMomentum_measurePreserving a ha).integral_comp e.measurableEmbedding,
          integral_withDensity_eq_integral_toReal_smul (expDensity_measurable a) (by simp [expDensity])]
        simp only [expDensity, ENNReal.toReal_ofReal
          (div_nonneg (Real.exp_pos _).le ha.le), smul_eq_mul] }
  refine LinearIsometryEquiv.ofSurjective A ?_
  intro f
  let g (p : Ioi (0 : ℝ)) := (((Real.sqrt p.val)⁻¹ : ℝ) : ℂ) * f (e.symm p)
  have hg₀ : AEStronglyMeasurable g areaRadialMeasure :=
    (Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp continuous_subtype_val).inv₀
      (fun p : Ioi (0 : ℝ) => (Real.sqrt_pos.mpr p.property).ne'))).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (logMomentum_symm_qmp a ha))
  have he : logMomentumRep a ha g = (f : ℝ → ℂ) := by
    funext u
    change (Real.sqrt (Real.exp u/a) : ℂ) * ((((Real.sqrt (Real.exp u/a))⁻¹ : ℝ) : ℂ) *
      f (e.symm (e u))) = f u
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (div_pos (Real.exp_pos _) ha)).ne',
      Complex.ofReal_one, one_mul, e.symm_apply_apply]
  have hg : MemLp g 2 areaRadialMeasure := (logMomentum_memLp_iff a ha hg₀).1 (he.symm ▸ Lp.memLp f)
  refine ⟨hg.toLp g, Lp.ext ?_⟩
  change (logMomentumMap a ha (hg.toLp g) : ℝ → ℂ) =ᵐ[volume] f
  filter_upwards [logMomentumMap_ae a ha (hg.toLp g),
    (logMomentum_qmp a ha).ae_eq_comp hg.coeFn_toLp] with u h₁ h₂
  have h₃ := congrFun he u
  change hg.toLp g (e u) = g (e u) at h₂
  have h₄ : logMomentumRep a ha (hg.toLp g) u = logMomentumRep a ha g u := by
    change _ * hg.toLp g (e u) = _ * g (e u)
    rw [h₂]
  exact h₁.trans (h₄.trans h₃)

theorem radialLogEquiv_ae (a : ℝ) (ha : 0 < a) (f : AreaRadialLp) :
    (radialLogEquiv a ha f : ℝ → ℂ) =ᵐ[volume] fun u =>
      (Real.sqrt (Real.exp u/a) : ℂ) * f (logMomentum a ha u) :=
  logMomentumMap_ae a ha f

/-- The log coordinate transports the continuous energy multiplier with
the same momentum convention as its Jacobian. -/
theorem radialLogEquiv_halfGraph (a : ℝ) (ha : 0 < a) (v z : AreaRadialLp) :
    (radialLogEquiv a ha v,radialLogEquiv a ha z) ∈ logHalfGraph ↔
      (z : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure] fun p =>
        (Real.sqrt (a*p.val) : ℂ) * v p := by
  let e := logMomentum a ha
  have hs (u : ℝ) : Real.sqrt (a*(e u).val) = Real.exp (u/2) := by
    change Real.sqrt (a*(Real.exp u/a)) = Real.exp (u/2)
    rw [mul_div_cancel₀ _ ha.ne']
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.exp_pos _).le).mp
    rw [Real.sq_sqrt (Real.exp_pos _).le, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hLog := radialLogEquiv_ae a ha v
  have hEnergy := radialLogEquiv_ae a ha z
  change ((radialLogEquiv a ha z : LogFrequencyL2) : ℝ → ℂ) =ᵐ[volume]
    (fun u => halfWeight u * radialLogEquiv a ha v u) ↔ _
  constructor
  · intro h
    have h' : (fun u => z (e u)) =ᵐ[volume] fun u =>
        (Real.sqrt (a*(e u).val) : ℂ) * v (e u) := by
      filter_upwards [h,hLog,hEnergy] with u h₁ h₂ h₃
      change radialLogEquiv a ha z u = halfWeight u * radialLogEquiv a ha v u at h₁
      rw [h₂,h₃,halfWeight] at h₁
      rw [hs]
      apply mul_left_cancel₀ (a := (Real.sqrt (Real.exp u/a) : ℂ))
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos (Real.exp_pos _) ha)).ne')
      exact h₁.trans (mul_left_comm _ _ _)
    have hBack := (logMomentum_symm_qmp a ha).ae_eq_comp h'
    change (fun p => z (e (e.symm p))) =ᵐ[areaRadialMeasure] fun p =>
      (Real.sqrt (a*(e (e.symm p)).val) : ℂ) * v (e (e.symm p)) at hBack
    simpa only [MeasurableEquiv.apply_symm_apply] using hBack
  · intro h
    filter_upwards [(logMomentum_qmp a ha).ae_eq_comp h,hLog,hEnergy] with u h₁ h₂ h₃
    change z (e u) = (Real.sqrt (a*(e u).val) : ℂ) * v (e u) at h₁
    rw [h₂,h₃,h₁,hs,halfWeight]
    ring

end QG.Scalar.Measurements.Area.Resolvent
