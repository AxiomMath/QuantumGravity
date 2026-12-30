import QG.Scalar.Measurements.NullFaces.Flux.StationProbeEven
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxAffine
import QG.Scalar.Measurements.Stations.Waves.StationWaveReadClosure

/-! The affine skew against a regular probe in a single Dirichlet mode. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Classical ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private stationFluxAffine_image stationFluxAffine_mode
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAffine
open private single_integral_eq_inner from QG.Scalar.Measurements.Stations.Waves.StationWaveReadClosure

set_option autoImplicit false

/-- The radial skew for a single Dirichlet mode uses only the probe on the open affine interval. -/
theorem stationProbeAffine {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b : ℝ} (D : Canonical.Null.Diamond e b z)
    {F G : Profile} (hF : energyDomain true D.B F)
    (m : ModeIndex) (hOnly : ∀ j, j ≠ m → F j = 0)
    {g : ℝ → ℝ} (hg : ∀ t ∈ Icc 0 D.B, ContDiffAt ℝ 1 g t)
    (hG : EqOn (G m) g (Ioo 0 D.B)) :
    HasSum (stationProbeSkew D F G)
      (c.hbar * ∫ t in (0:ℝ)..D.B, F m t * deriv g t - deriv (F m) t * g t) := by
  have hB : 0 < D.B := D.regular.2.2.2.2.2.2.1
  have hgOn : ContDiffOn ℝ 1 g (Icc 0 D.B) :=
    fun t ht => (hg t ht).contDiffWithinAt
  have hgAC : AbsolutelyContinuousOnInterval g 0 D.B := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rwa [uIcc_of_le hB.le]
  have hDeriv : ContinuousOn (deriv g) (Icc 0 D.B) := fun t ht =>
    ((hg t ht).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hPos := (single_integral_eq_inner hB m (facePosition_memLp hB hF) hDeriv).1
  have hVel := (single_integral_eq_inner hB m (faceDerivative_memLp hF) hgOn.continuousOn).1
  change IntervalIntegrable (fun t => deriv (F m) t * g t) volume 0 D.B at hVel
  have hInt : IntegrableOn (fun t => F m t * deriv g t - deriv (F m) t * g t) (Ioo 0 D.B) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hB.le).mp (hPos.sub hVel)
  let gRad (r : ℝ) := Real.sqrt c.hbar * g (D.affine r)
  have hm : stationProbeSkew D F G m =
      c.hbar * ∫ t in (0:ℝ)..D.B, F m t * deriv g t - deriv (F m) t * g t := by
    calc
      _ = ∫ r in Ioc 0 D.rim, stationFluxLowSkew (stationProbeAction D F m) gRad r := by
        rw [stationProbeSkew,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        have hNear : stationProbeAction D G m =ᶠ[𝓝 r] gRad :=
          (isOpen_Ioo.eventually_mem hr).mono fun s hs =>
            congrArg (Real.sqrt c.hbar * ·) (hG (stationFluxAffine_image D ▸ mem_image_of_mem _ hs))
        simp only [stationFluxLowSkew,hNear.eq_of_nhds,hNear.deriv_eq]
      _ = _ := (stationFluxAffine_mode D (hF.2.1 m) hgAC hInt).2
  rw [← hm]
  have hzero (j : ModeIndex) (hj : j ∉ ({m} : Finset ModeIndex)) : stationProbeSkew D F G j = 0 := by
    have hne : j ≠ m := by simpa using hj
    have hAction : stationProbeAction D F j = fun _ => 0 := by
      funext r
      simp [stationProbeAction, hOnly j hne]
    simp [stationProbeSkew, stationFluxLowSkew, hAction]
  simpa only [Finset.sum_singleton] using hasSum_sum_of_ne_finset_zero hzero

end QG.Scalar.Measurements.Stations
