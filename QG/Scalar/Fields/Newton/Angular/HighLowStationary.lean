import QG.Scalar.Fields.Newton.Angular.HighLowAction
import QG.Scalar.Laboratory.Newton.Densities.NewtonStationaryTest

/-! Quadratic scaled testing on the stationary graph and its Hilbert chart. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry Geometry.Dirichlet
open QG.Scalar.Laboratory Scattering
open private coordinateGradient coordinateGradient_analytic
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private low_linear_bound from QG.Scalar.Fields.Newton.Angular.HighLowMonomial
open private smooth_slope from QG.Scalar.Laboratory.Newton.Densities.NewtonStationaryTest

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace
private local instance : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe

private theorem low_stationary_smooth {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B) :
    ∃ K > (0 : ℝ), ∀ᶠ z : E in 𝓝 0, ContinuousAt (coordinateGradient G) z ∧
      ∀ {y : Amp} (hy : SmoothEnergy y), trialStrongPoint (hy 2) = z →
      ∀ {s : ℝ} (hs : 0 < s) {v : Amp} (hv : SmoothEnergy v),
        |trialWeakPhasePair (coordinateGradient G z - z) (trialStrongPoint (hv 2))| ≤
          K * ‖z‖ ^ 2 * ‖newtonPhaseDilation hs (trialStrongPoint (hv 2))‖ := by
  obtain ⟨a, K, ha, hK, ⟨ε, hε, hEq⟩, test⟩ := high_low_action B
  let L := Real.sqrt (Fintype.card Component)
  let g := fun z : E => ((z.val, B.w z.val) : FieldInput)
  have hw : Tendsto (fun z : E => B.w z.val) (𝓝 0) (𝓝 0) := by
    have h := B.graph_flat.continuousAt.tendsto
    rw [B.graph_zero] at h
    exact h.comp (freeSpace.subtypeL.continuous.tendsto (0 : E))
  have hg : Tendsto g (𝓝 0) (𝓝 0) :=
    (freeSpace.subtypeL.continuous.tendsto (0 : E)).prodMk_nhds hw
  have hwDiff : DifferentiableAt ℝ (fun z : E => B.w z.val) 0 := by
    have h : DifferentiableAt ℝ B.w (freeSpace.subtypeL (0 : E)) := by
      rw [map_zero]
      exact B.graph_flat.differentiableAt
    exact h.comp (0 : E) freeSpace.subtypeL.differentiableAt
  have hgDiff : DifferentiableAt ℝ g 0 := freeSpace.subtypeL.differentiableAt.prodMk hwDiff
  obtain ⟨M, hM, hGraph⟩ := low_linear_bound hgDiff (by simp [g, B.graph_zero])
  have hN : Tendsto (fun z : E => L * ‖z‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using (continuous_norm.tendsto (0 : E)).const_mul L
  have hSum : Tendsto (fun z : E => L * ‖z‖ + ‖B.w z.val‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero, add_zero] using hN.add hw.norm
  refine ⟨K * M ^ 2, by positivity, ?_⟩
  filter_upwards [(coordinateGradient_analytic G).eventually_analyticAt,
    hg.eventually ha.eventually_analyticAt, hg.eventually test, hGraph,
    hN.eventually_lt_const G.positive, hSum.eventually_lt_const hε]
    with z hCont haz hTest hSizeGraph hsize htotal
  refine ⟨hCont.continuousAt, ?_⟩
  intro y hy hyz s hs v hv
  subst z
  have hY := xNorm_le_coordinates (hy 2)
  have slope := smooth_slope G hEq hy hv (hY.trans_lt hsize)
    ((add_le_add_left hY _).trans_lt htotal) haz
  rw [map_sub, sub_apply, slope, ← newton_stationary_hessian G ha hε hEq hy hv
    (B.w (coordinates 2 y))]
  refine (hTest hs hv).trans ?_
  calc
    _ ≤ K * (M * ‖trialStrongPoint (hy 2)‖) ^ 2 *
        ‖newtonPhaseDilation hs (trialStrongPoint (hv 2))‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hSizeGraph 2) hK.le)
        (norm_nonneg _)
    _ = _ := by ring

/-- The quadratic gain survives passage from smooth representatives to the
order-two Hilbert chart by continuity of both scaled tests. -/
theorem high_low_stationary {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ z : E, ‖z‖ ≤ r →
      ∀ {s : ℝ} (hs : 0 < s) (v : E),
        |trialWeakPhasePair (coordinateGradient G z - z) v| ≤
          K * ‖z‖ ^ 2 * ‖newtonPhaseDilation hs v‖ := by
  obtain ⟨K, hK, h⟩ := low_stationary_smooth G
  obtain ⟨r, hr, test⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r/2, K, half_pos hr, hK, ?_⟩
  intro z hz s hs v
  obtain ⟨y, hy, hz'⟩ := freeSpace_realize z.property
  obtain ⟨w, hw, hv'⟩ := freeSpace_realize v.property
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
  refine le_of_tendsto_of_tendsto ht.abs (((hZ.norm.pow 2).const_mul K).mul hD.norm) ?_
  filter_upwards [(hZ.dist tendsto_const_nhds).eventually_lt_const hz₀] with n hn
  exact (test hn).2 (energyCutoff_smooth hy n) rfl hs (energyCutoff_smooth hw n)

end QG.Scalar.Fields
