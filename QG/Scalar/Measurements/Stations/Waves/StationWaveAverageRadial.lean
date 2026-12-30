import QG.Scalar.Measurements.Stations.Waves.StationWaveAverage
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Radial differentiation of a time average on an interior optical rectangle. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Metric
open private radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

variable {l d : ℝ} {Y : ℝ × ℝ → ℂ} {ψ : ℝ → ℝ}

private theorem stationWaveAverage_deriv (hl : 0 < l) (k : ℤ)
    (hY : ∀ p ∈ Icc (0:ℝ) l ×ˢ Ioo (0:ℝ) d, ContDiffAt ℝ 1 Y p)
    (hψ : Continuous ψ) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) d) :
    HasDerivAt (stationWaveAverage l k Y ψ)
      (stationWaveAverage l k (radialSliceDeriv Y) ψ r) r := by
  let f (Z : ℝ × ℝ → ℂ) (t x : ℝ) :=
    Z (t,x) * (ψ t : ℂ) * (fourier k (t : AddCircle l) : ℂ)
  let U := Icc (0:ℝ) l ×ˢ Ioo (0:ℝ) d
  have hF {Z : ℝ × ℝ → ℂ} (hZ : ContinuousOn Z U) :
      ContinuousOn (Function.uncurry (f Z)) U :=
    (hZ.mul ((Complex.continuous_ofReal.comp hψ).comp continuous_fst).continuousOn).mul
      (((map_continuous (fourier k)).comp (AddCircle.continuous_mk' l)).comp
        continuous_fst).continuousOn
  have hc := hF (Z := Y) fun p hp => (hY p hp).continuousAt.continuousWithinAt
  have hd := hF (Z := radialSliceDeriv Y) fun p hp =>
    (radialSliceDeriv_contDiffAt (m := 0) (hY p hp)).continuousAt.continuousWithinAt
  have hInt {Z : ℝ × ℝ → ℂ} (h : ContinuousOn (Function.uncurry (f Z)) U)
      {x : ℝ} (hx : x ∈ Ioo (0:ℝ) d) : IntervalIntegrable (fun t => f Z t x) volume 0 l :=
    (h.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht,hx⟩)).intervalIntegrable_of_Icc hl.le
  obtain ⟨δ,hδ,inside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_Ioo.mem_nhds hr)
  obtain ⟨L,hL⟩ := (isCompact_Icc.prod (isCompact_closedBall r δ)).bddAbove_image
    (hd.norm.mono (prod_mono Subset.rfl inside))
  have ht {t : ℝ} (h : t ∈ uIoc 0 l) : t ∈ Icc 0 l := by
    rw [uIoc_of_le hl.le] at h
    exact Ioc_subset_Icc_self h
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => f Y t x) (F' := fun x t => f (radialSliceDeriv Y) t x)
    (bound := fun _ => L) (Metric.closedBall_mem_nhds r hδ)
    ((isOpen_Ioo.eventually_mem hr).mono fun _ hx => by
      simpa only [uIoc_of_le hl.le] using (hInt hc hx).aestronglyMeasurable)
    (hInt hc hr) (by simpa only [uIoc_of_le hl.le] using (hInt hd hr).aestronglyMeasurable)
    (.of_forall fun t h x hx => hL ⟨(t,x),⟨ht h,hx⟩,rfl⟩)
    intervalIntegrable_const ?_).2
  refine Eventually.of_forall fun t h x hx => ?_
  have hx' : ContDiffAt ℝ 1 (fun y => Y (t,y)) x :=
    (hY (t,x) ⟨ht h,inside hx⟩).comp x (contDiffAt_const.prodMk contDiffAt_id)
  exact ((hx'.differentiableAt one_ne_zero).hasDerivAt.mul_const _).mul_const _

theorem stationWaveAverageRadial (hl : 0 < l) (k : ℤ)
    (hY : ∀ p ∈ Icc (0:ℝ) l ×ˢ Ioo (0:ℝ) d, ContDiffAt ℝ 2 Y p)
    (hψ : Continuous ψ) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) d) :
    let Z := stationWaveAverage l k Y ψ
    DifferentiableAt ℝ Z r ∧ HasDerivAt (deriv Z)
      (stationWaveAverage l k (fun p => deriv (deriv (fun x => Y (p.1,x))) p.2) ψ r) r := by
  intro Z
  have h₁ {x : ℝ} (hx : x ∈ Ioo (0:ℝ) d) := stationWaveAverage_deriv hl k
    (Y := Y) (d := d) (fun p hp => (hY p hp).of_le (by norm_num)) hψ hx
  have h₂ := stationWaveAverage_deriv hl k (Y := radialSliceDeriv Y)
    (d := d) (fun p hp => radialSliceDeriv_contDiffAt (m := 1) (hY p hp)) hψ hr
  exact ⟨(h₁ hr).differentiableAt, h₂.congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hr).mono fun _ hx => (h₁ hx).deriv)⟩

theorem stationWaveAverageContinuous (hl : 0 < l) (k : ℤ)
    (hY : ContinuousOn Y (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d)) (hψ : Continuous ψ) :
    ContinuousOn (stationWaveAverage l k Y ψ) (Icc 0 d) := by
  let c (s : ℝ) : ℝ := projIcc 0 l hl.le s
  have hc : Continuous c := (LipschitzWith.projIcc hl.le).continuous.subtype_val
  have hCont : Continuous (Function.uncurry (fun (r : Icc (0:ℝ) d) t =>
      Y (c t,r) * (ψ t : ℂ) * (fourier k (t : AddCircle l) : ℂ))) :=
    ((hY.comp_continuous ((hc.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))
      (fun p => ⟨(projIcc _ _ hl.le p.2).2,p.1.2⟩)).mul
      ((Complex.continuous_ofReal.comp hψ).comp continuous_snd)).mul
      (((map_continuous (fourier k)).comp (AddCircle.continuous_mk' l)).comp continuous_snd)
  rw [continuousOn_iff_continuous_domRestrict]
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hCont 0 l).congr ?_
  intro r
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hl.le] at ht
  simp only [c,projIcc_of_mem _ ht]

end QG.Scalar.Measurements.Stations
