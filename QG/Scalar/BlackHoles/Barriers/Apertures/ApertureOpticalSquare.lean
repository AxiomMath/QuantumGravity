import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOptics
import QG.Canonical.BlackHoles.ReleasedColumn
import Mathlib.MeasureTheory.Function.L2Space

/-! The actual two aperture ports preserve the Fourier L² domain. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel.BH (Barrier Schedule Tag M Wave)
open QG.Canonical.Aperture
open scoped ENNReal

namespace QG.Scalar.Barriers

variable {F : Barrier} {E : Family F} {s : Schedule} {b : Travel E s} {l : Tag}

private theorem aperture_coordinate_quasiMeasurePreserving (y : Optics b l) {U : ℝ}
    (hp : ∀ v, 0 < deriv (y.coordinate U) v) :
    Measure.QuasiMeasurePreserving (y.coordinate U) volume volume := by
  let φ := y.coordinate U
  have hd (v : ℝ) : DifferentiableAt ℝ φ v := differentiableAt_of_deriv_ne_zero (hp v).ne'
  have hc : Continuous φ := continuous_iff_continuousAt.mpr fun v => (hd v).continuousAt
  have hs := aperture_coordinate_surjective y hc
  have hmon := strictMono_of_deriv_pos hp
  let d := fun v => ENNReal.ofReal |deriv φ v|
  have hmap : Measure.map φ (volume.withDensity d) = volume := by
    have h := map_withDensity_abs_det_fderiv_eq_addHaar (μ := (volume : Measure ℝ))
      (s := univ) MeasurableSet.univ.nullMeasurableSet
      (fun v _ => (hd v).hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt) hmon.injective.injOn
    have hφ : range φ = univ := hs.range_eq
    simpa only [d, Measure.restrict_univ, image_univ, hφ,
      ContinuousLinearMap.det_toSpanSingleton] using h
  have hac : volume ≪ volume.withDensity d :=
    withDensity_absolutelyContinuous' ((measurable_deriv φ).abs.ennreal_ofReal.aemeasurable)
      (Eventually.of_forall fun v => (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hp v).ne')).ne')
  refine ⟨hc.measurable, Measure.AbsolutelyContinuous.mk fun t ht hz => ?_⟩
  rw [Measure.map_apply hc.measurable ht]
  apply hac
  rwa [← Measure.map_apply hc.measurable ht, hmap]

/-- A positive aperture coordinate derivative ensures separate L² existence
of the transmitted and reflected samples, including for sharply masked input. -/
theorem aperture_optical_memLp (y : Optics b l) {U : ℝ}
    (hp : ∀ v, 0 < deriv (y.coordinate U) v) {g : Wave} (hg : MemLp g 2 volume) :
    MemLp (fun v => (optics y U g v).1) 2 volume ∧
      MemLp (fun v => (optics y U g v).2) 2 volume := by
  let φ := y.coordinate U
  let A := fun v =>
    y.stage (U-v) * Real.arctan (y.η (U/(M l)^(3/2:ℝ)) * Real.sqrt (lossRate b l U v))
  let p := fun v => Real.sqrt (deriv φ v) • g (φ v)
  have hA : Measurable A := by
    have hstage : Measurable (fun v : ℝ => y.stage (U-v)) :=
      ((y.smooth.1 0).2.continuous.comp (continuous_const.sub continuous_id)).measurable
    have hrate : Measurable (lossRate b l U) := (measurable_deriv (path b l U)).neg
    exact hstage.mul (Real.continuous_arctan.measurable.comp
      (measurable_const.mul (Real.continuous_sqrt.measurable.comp hrate)))
  have hP : AEStronglyMeasurable p volume :=
    (Real.continuous_sqrt.measurable.comp (measurable_deriv φ)).aestronglyMeasurable.smul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (aperture_coordinate_quasiMeasurePreserving y hp))
  have hT : AEStronglyMeasurable (fun v => (optics y U g v).1) volume :=
    (Real.continuous_cos.measurable.comp hA).aestronglyMeasurable.smul hP
  have hR : AEStronglyMeasurable (fun v => (optics y U g v).2) volume :=
    (Real.continuous_sin.measurable.comp hA).aestronglyMeasurable.smul hP
  have hd (v : ℝ) : DifferentiableAt ℝ φ v := differentiableAt_of_deriv_ne_zero (hp v).ne'
  have hs : Function.Surjective φ :=
    aperture_coordinate_surjective y (continuous_iff_continuousAt.mpr fun v => (hd v).continuousAt)
  have hSub := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    (s := univ) MeasurableSet.univ (fun v _ => (hd v).hasDerivAt.hasDerivWithinAt)
    ((strictMono_of_deriv_pos hp).monotone.monotoneOn univ) (fun v => ‖g v‖^2)
  rw [image_univ, hs.range_eq, integrableOn_univ, integrableOn_univ] at hSub
  have hI : Integrable (fun v => deriv φ v * ‖g (φ v)‖^2) :=
    hSub.mp ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
  refine ⟨(memLp_two_iff_integrable_sq_norm hT).mpr ?_,
    (memLp_two_iff_integrable_sq_norm hR).mpr ?_⟩
  · apply hI.mono_nonneg ((continuous_norm.pow 2).comp_aestronglyMeasurable hT)
      (Eventually.of_forall fun _ => sq_nonneg _)
    exact Eventually.of_forall fun v => (le_add_of_nonneg_right (sq_nonneg _)).trans_eq
      (aperture_optics_norm y g (hp v).le)
  · apply hI.mono_nonneg ((continuous_norm.pow 2).comp_aestronglyMeasurable hR)
      (Eventually.of_forall fun _ => sq_nonneg _)
    exact Eventually.of_forall fun v => (le_add_of_nonneg_left (sq_nonneg _)).trans_eq
      (aperture_optics_norm y g (hp v).le)

theorem aperture_opticalSquare (y : Optics b l) {u : ℝ}
    (hp : ∀ v, 0 < deriv (y.coordinate (u/M l)) v) :
    QG.Canonical.ReleasedColumn.opticalSquare y u :=
  fun _ hg => aperture_optical_memLp y hp hg

end QG.Scalar.Barriers
