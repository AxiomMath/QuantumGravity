import QG.Geometry.Constraints.Sphere
import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiChart
import Mathlib.MeasureTheory.Function.Jacobian

/-! Polar integration of a metric test in a compact part of the actual Bondi chart. -/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null

set_option autoImplicit false
set_option maxHeartbeats 1100000

local instance launchVolumeHaar : (volume : Measure QuotientPoint).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

/-- The spherical average uses the coordinate radius of the physical point.
The change from the two chart variables is separate from this area factor. -/
theorem stationLaunchPolar {K : Set QuotientPoint} (hK : IsCompact K)
    {q : QuotientPoint → QuotientPoint} (hSmooth : ∀ a ∈ K, DifferentiableAt ℝ q a)
    (hinj : InjOn q K) (hpos : ∀ a ∈ K, 0 < (q a).2)
    {F : Four → ℝ} (hF : Continuous F) (hc : HasCompactSupport F)
    (hzero : ∀ p : Four, (p.1,‖p.2‖) ∉ q '' K → F p = 0) :
    (∫ p, F p) = ∫ a in K, |(fderiv ℝ q a).det| *
      ((q a).2^2 * ∫ n : Angle, F (radialMap q a n.val) ∂solid) := by
  let Y := q '' K
  have hY : IsCompact Y := hK.image_of_continuousOn
    (fun a ha => (hSmooth a ha).continuousAt.continuousWithinAt)
  let G (y : QuotientPoint) := y.2^2 * ∫ n : Angle, F (y.1,y.2 • n.val) ∂solid
  have hg : Continuous G := by
    let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
    let : IsFiniteMeasure solid := by unfold solid; infer_instance
    have h := continuous_parametric_integral_of_continuous (μ := solid)
      (f := fun (y : QuotientPoint) (n : Angle) => F (y.1,y.2 • n.val))
      (hF.comp (continuous_fst.fst.prodMk (continuous_fst.snd.smul continuous_snd.subtype_val)))
      isCompact_univ
    simp only [setIntegral_univ] at h
    exact (continuous_snd.pow 2).mul h
  have hi : Integrable (Y.indicator G) :=
    (integrable_indicator_iff hY.measurableSet).mpr (hg.continuousOn.integrableOn_compact hY)
  have hPolar (t : ℝ) :
      (∫ x, F (t,x)) = ∫ r : ℝ, Y.indicator G (t,r) := by
    have hc' : HasCompactSupport (fun x => F (t,x)) := by
      apply HasCompactSupport.intro (hc.image continuous_snd)
      exact fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx ⟨(t,x),h,rfl⟩
    have hSlice : Integrable (fun x => F (t,x)) :=
      (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport hc'
    rw [QG.Geometry.polar_integral hSlice, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    change (Ioi (0 : ℝ)).indicator
      (fun s => s^2 * ∫ n : Angle, F (t,s • n.val) ∂solid) r = Y.indicator G (t,r)
    by_cases hy : (t,r) ∈ Y
    · obtain ⟨a,ha,he⟩ := hy
      have hr : r ∈ Ioi (0 : ℝ) := by
        have hr := hpos a ha
        rw [he] at hr
        exact hr
      rw [indicator_of_mem hr,indicator_of_mem (show (t,r) ∈ Y from ⟨a,ha,he⟩)]
    rw [indicator_of_notMem hy]
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hr]
      have hVan (n : Angle) : F (t,r • n.val) = 0 := by
        apply hzero
        simpa only [norm_smul,mem_sphere_zero_iff_norm.mp n.property,mul_one,Real.norm_eq_abs,
          abs_of_pos (show 0 < r from hr)] using hy
      simp only [hVan,integral_zero,mul_zero]
    · rw [indicator_of_notMem hr]
  calc
    (∫ p, F p) = ∫ y, Y.indicator G y := by
      rw [show (volume : Measure Four) = volume.prod volume from rfl,
        integral_prod _ (hF.integrable_of_hasCompactSupport hc),
        show (volume : Measure QuotientPoint) = volume.prod volume from rfl, integral_prod _ hi]
      exact integral_congr_ae (ae_of_all _ hPolar)
    _ = ∫ y in q '' K, G y := integral_indicator hY.measurableSet
    _ = _ := by
      rw [integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet
        (fun a ha => (hSmooth a ha).hasFDerivAt.hasFDerivWithinAt) hinj]
      simp only [G,smul_eq_mul,radialMap]

end QG.Scalar.Measurements.Stations
