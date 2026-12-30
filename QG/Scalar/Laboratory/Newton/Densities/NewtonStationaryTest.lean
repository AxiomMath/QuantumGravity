import QG.Scalar.Laboratory.Newton.Flow.NewtonActionTest
import QG.Scalar.Laboratory.Newton.Densities.NewtonStationaryHessian
import QG.Scalar.Laboratory.Newton.Densities.NewtonTestGradient

/-! Scaled testing of the nonlinear stationary gradient and the
physical remainder, first on smooth data and then throughout the
order-two Hilbert chart. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry Geometry.Dirichlet
open Scattering
open private coordinateGradient coordinateGradient_at coordinateGradient_analytic
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private graph_action_analyticAt energy_fderiv_of_stationary free_action_fderiv_agrees
  from QG.Scalar.Geometry.Dirichlet.ReducedSlope

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace
private local instance : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe

private theorem smooth_slope {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)
    {a : FieldInput → ℝ} {ε : ℝ}
    (hEq : ∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < ε →
      a (coordinates 2 y,p) = B.A (coordinates 2 y,p))
    {y v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v)
    (hyG : xNorm 2 y < G.radius)
    (hsmall : xNorm 2 y + ‖B.w (coordinates 2 y)‖ < ε)
    (ha : AnalyticAt ℝ a (coordinates 2 y,B.w (coordinates 2 y))) :
    trialWeakPhasePair (coordinateGradient G (trialStrongPoint (hy 2))) (trialStrongPoint (hv 2)) =
      fderiv ℝ a (coordinates 2 y,B.w (coordinates 2 y)) (coordinates 2 v,0) := by
  have hb : inBall B.radius y := ⟨hy 2,hyG.trans_le G.subset⟩
  rw [coordinateGradient_at, trialWeakPhasePair_physical, ← G.slope_eq ⟨hy 2,hyG⟩ (hv 2),
    energy_fderiv_of_stationary B hb hy]
  exact free_action_fderiv_agrees hEq hy hv _ hsmall ha.differentiableAt
    (graph_action_analyticAt B hb).differentiableAt

private theorem smooth_test {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B) :
    ∃ K > (0:ℝ), ∀ᶠ z : E in 𝓝 0, ContinuousAt (coordinateGradient G) z ∧
      ∀ {y : Amp} (hy : SmoothEnergy y), trialStrongPoint (hy 2) = z →
      ∀ {s : ℝ} (hs : 0 < s) {v : Amp} (hv : SmoothEnergy v),
        |trialWeakPhasePair (coordinateGradient G z - z) (trialStrongPoint (hv 2))| ≤
          K * ‖newtonPhaseDilation hs (trialStrongPoint (hv 2))‖ := by
  obtain ⟨a,K,ha,hK,⟨ε,hε,hEq⟩,test⟩ := newton_action_test B
  let L := Real.sqrt (Fintype.card Component)
  let g := fun z : E => ((z.val,B.w z.val) : FieldInput)
  have hw : Tendsto (fun z : E => B.w z.val) (𝓝 0) (𝓝 0) := by
    have h := B.graph_flat.continuousAt.tendsto
    rw [B.graph_zero] at h
    exact h.comp (freeSpace.subtypeL.continuous.tendsto (0 : E))
  have hg : Tendsto g (𝓝 0) (𝓝 0) :=
    (freeSpace.subtypeL.continuous.tendsto (0 : E)).prodMk_nhds hw
  have hN : Tendsto (fun z : E => L * ‖z‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using (continuous_norm.tendsto (0 : E)).const_mul L
  have hSum : Tendsto (fun z : E => L * ‖z‖ + ‖B.w z.val‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero,add_zero] using hN.add hw.norm
  refine ⟨K,hK,?_⟩
  filter_upwards [(coordinateGradient_analytic G).eventually_analyticAt,
    hg.eventually ha.eventually_analyticAt,hg.eventually test,
    hN.eventually_lt_const G.positive,hSum.eventually_lt_const hε]
    with z hCont haz hTest hsize htotal
  refine ⟨hCont.continuousAt,?_⟩
  intro y hy hyz s hs v hv
  subst z
  have hY := xNorm_le_coordinates (hy 2)
  have slope := smooth_slope G hEq hy hv (hY.trans_lt hsize)
    ((add_le_add_left hY _).trans_lt htotal) haz
  rw [map_sub, sub_apply, slope, ← newton_stationary_hessian G ha hε hEq hy hv
    (B.w (coordinates 2 y))]
  exact hTest hs hv

/-- Remove the vacuum Hessian in the Hilbert phase chart. One ball
works for all positive rescalings of the test direction. -/
theorem newton_stationary_test {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ z : E, ‖z‖ ≤ r →
      ∀ {s : ℝ} (hs : 0 < s) (v : E),
        |trialWeakPhasePair (coordinateGradient G z - z) v| ≤ K * ‖newtonPhaseDilation hs v‖ := by
  obtain ⟨K,hK,h⟩ := smooth_test G
  obtain ⟨r,hr,test⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r/2,K,half_pos hr,hK,?_⟩
  intro z hz s hs v
  obtain ⟨y,hy,hz'⟩ := freeSpace_realize z.property
  obtain ⟨w,hw,hv'⟩ := freeSpace_realize v.property
  let Z n := trialStrongPoint (energyCutoff_smooth hy n 2)
  let V n := trialStrongPoint (energyCutoff_smooth hw n 2)
  have hZ : Tendsto Z atTop (𝓝 z) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => coordinates 2 (energyCutoff n y)) atTop (𝓝 z.val)
    rw [← hz']
    exact coordinates_cutoff_tendsto hy
  have hV : Tendsto V atTop (𝓝 v) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => coordinates 2 (energyCutoff n w)) atTop (𝓝 v.val)
    rw [← hv']
    exact coordinates_cutoff_tendsto hw
  have hz₀ : dist z 0 < r := (dist_zero_right z).trans_lt (hz.trans_lt (half_lt_self hr))
  have hG := ((test hz₀).1.tendsto.comp hZ).sub hZ
  have hPair : Continuous (fun p : E × E => trialWeakPhasePair p.1 p.2) :=
    (trialWeakPhasePair.continuous.comp continuous_fst).clm_apply continuous_snd
  have ht := (hPair.tendsto _).comp (hG.prodMk_nhds hV)
  have hD := ((newtonPhaseDilation hs).continuous.tendsto _).comp hV
  refine le_of_tendsto_of_tendsto ht.abs (hD.norm.const_mul K) ?_
  filter_upwards [(hZ.dist tendsto_const_nhds).eventually_lt_const hz₀] with n hn
  exact (test hn).2 (energyCutoff_smooth hy n) rfl hs (energyCutoff_smooth hw n)

/-- The same scale gain for the actual uncut physical gradient
after both inverse-shear corrections. -/
theorem newton_physical_test (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ z : E, ‖z‖ ≤ r →
      ∀ {s : ℝ} (hs : 0 < s) (v : E),
      |trialWeakPhasePair ((trialEinsteinPhysicalGradient c).gradient z) v| ≤
        C * ‖newtonPhaseDilation hs v‖ :=
  newton_test_gradient c newton_stationary_test

end QG.Scalar.Laboratory
