import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListConeWeightedRay
import QG.Scalar.Dynamics.Radiation.Counting.LargeConeWeightedIdentity
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpConeTestDensity
import QG.Scalar.Dynamics.Radiation.Counting.LargeConeBoundaryScaling

/-! Analytic continuation of the integrated spinor identity on each label ray. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Matrix QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_smul energyData_smul)

set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

namespace ConeFrame

variable {c : Constants} (A : ConeFrame c) (B : StationaryEnergy c)

private abbrev Data := (Phase × Spinor) × ConeSpin

private def point (p : Data) : ConeInput :=
  (((p.1.1,B.w p.1.1),p.1.2),p.2)

private theorem point_zero : point B 0 = 0 := by
  simp [point,B.graph_zero]

private theorem point_analytic : AnalyticAt ℝ (point B) 0 := by
  have h : AnalyticAt ℝ (fun p : Data => p.1.1) 0 := analyticAt_fst.comp analyticAt_fst
  exact ((h.prod ((B.graph_analytic _ (Metric.mem_ball_self B.positive)).comp_of_eq h rfl)).prod
    (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd

/-- Subtract the bulk term so that the remaining expression must be
homogeneous of degree four in the label and spinor together. -/
private def boundary (p : Data) : ℝ :=
  c.gamma / 4 * (B.e p.1.1 * (p.1.2 ⬝ᵥ p.1.2)) - ∫ x, A.density (point B p) x

private theorem boundary_analytic : AnalyticAt ℝ (A.boundary B) 0 := by
  have hE : AnalyticAt ℝ (fun p : Data => B.e p.1.1) 0 :=
    (B.energy_analytic _ (Metric.mem_ball_self B.positive)).comp_of_eq
      (show AnalyticAt ℝ (fun p : Data => p.1.1) 0 from analyticAt_fst.comp analyticAt_fst) rfl
  have hu : AnalyticAt ℝ (fun p : Data => p.1.2) 0 := analyticAt_snd.comp analyticAt_fst
  have hv : AnalyticAt ℝ (fun p : Data => p.1.2 ⬝ᵥ p.1.2) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun r _ =>
      (analyticAt_pi_iff.mp hu r).mul (analyticAt_pi_iff.mp hu r)
  exact (analyticAt_const.mul (hE.mul hv)).sub
    (A.integral.1.comp_of_eq (point_analytic B) (point_zero B))

private theorem boundary_ray (z : Label) (u : Spinor) (w : ConeSpin) :
    let p : Data := ((coordinates 2 (energyData c z),u),w)
    ∀ᶠ t : ℝ in 𝓝 0, A.boundary B (t • p) =
      t^4 * (c.gamma / 4 * ∑ i, momentum3 z i * spinPair u (pauli i) u) := by
  intro p
  have ht : Tendsto (fun t : ℝ => t • p) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ p)
  have hp : Tendsto (point B) (𝓝 0) (𝓝 0) := by
    have h := (point_analytic B).continuousAt.tendsto
    rwa [point_zero] at h
  filter_upwards [cone_weighted_ray A B z,(hp.comp ht).eventually (cone_test_density A)]
    with t hray htest
  obtain ⟨hl,he,hc,hr,hn,hF⟩ := hray
  have hid : (∫ x, A.density (point B (t • p)) x) = c.gamma / 4 *
      (adm c (einsteinSolve c (t • z)) * ((t • u) ⬝ᵥ (t • u)) -
        ∑ i, momentum3 (t • z) i * spinPair (t • u) (pauli i) (t • u)) := by
    apply htest
    intro f
    have h := cone_weighted_identity A hl hc hr hn (t • u) f
    have hcoord : coordinates 2 (energyData c (t • z)) = t • coordinates 2 (energyData c z) := by
      rw [energyData_smul, coordinates_smul t (CarrierLabels.smoothLabels c z 2)]
    rw [hcoord] at h
    exact h hF
  unfold boundary
  rw [hid,← cone_boundary_scaling]
  change c.gamma / 4 * (B.e (t • coordinates 2 (energyData c z)) * ((t • u) ⬝ᵥ (t • u))) -
    _ = _
  rw [he]
  ring

/-- The weighted end calculation is only needed arbitrarily close to
zero on each ray. Analyticity in the strong coordinates gives one radius
for every label, including translates of arbitrarily large weighted norm. -/
theorem strong_identity :
    ∀ᶠ p : (Phase × Spinor) × ConeSpin in 𝓝 0, ∀ z : Label,
      coordinates 2 (energyData c z) = p.1.1 →
      (∫ x, A.density (((p.1.1,B.w p.1.1),p.1.2),p.2) x) =
        c.gamma / 4 * (B.e p.1.1 * (p.1.2 ⬝ᵥ p.1.2) -
          ∑ i, momentum3 z i * spinPair p.1.2 (pauli i) p.1.2) := by
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp
    (A.boundary_analytic B).eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds (0 : Data) hr] with p hp z hz
  let M := c.gamma / 4 * ∑ i, momentum3 z i * spinPair p.1.2 (pauli i) p.1.2
  have hf : AnalyticOnNhd ℝ (fun t : ℝ => A.boundary B (t • p)) (Set.Icc 0 1) := by
    intro t ht
    have hb : dist (t • p) 0 < r := by
      rw [dist_zero_right,norm_smul,Real.norm_of_nonneg ht.1]
      rw [Metric.mem_ball,dist_zero_right] at hp
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hp
    exact (hball hb).comp (f := fun a : ℝ => a • p) (analyticAt_id.smul analyticAt_const)
  have hg : AnalyticOnNhd ℝ (fun t : ℝ => t^4 * M) (Set.Icc 0 1) :=
    fun _ _ => (analyticAt_id.pow _).mul analyticAt_const
  have he : (fun t : ℝ => A.boundary B (t • p)) =ᶠ[𝓝 0] fun t => t^4 * M := by
    have h := A.boundary_ray B z p.1.2 p.2
    rw [hz] at h
    exact h
  have ht := hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Icc
    (Set.left_mem_Icc.mpr zero_le_one) he (Set.right_mem_Icc.mpr zero_le_one)
  change A.boundary B ((1 : ℝ) • p) = 1^4 * M at ht
  rw [one_smul,one_pow,one_mul,boundary] at ht
  rw [mul_sub]
  change (∫ x, A.density (point B p) x) = _ - M
  rw [← ht,sub_sub_cancel]

end ConeFrame

end QG.Scalar.Dynamics.Radiation
