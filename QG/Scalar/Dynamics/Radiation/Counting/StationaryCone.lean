import QG.Scalar.Dynamics.Radiation.Counting.ConeContinuation
import QG.Scalar.Dynamics.Radiation.Counting.ConeEquation
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListConeFrame
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpConeNonnegative
import QG.Scalar.Geometry.Dirichlet.EinsteinStationary

/-! The stationary energy dominates spatial momentum in the strong chart. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open QG.Canonical.BH.RegularFlow (Phase coordinates)
open QG.Scalar.Geometry (coordinates_norm_le_xNorm)

set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

private theorem cone_strong_labels {c : Constants} (A : ConeFrame c) (B : StationaryEnergy c) :
    ∃ ρ > (0 : ℝ), ∀ z : Label, inBall ρ (energyData c z) →
      ‖momentum3 z‖ ≤ B.E (energyData c z) := by
  obtain ⟨w,hw,hwa,hpauli⟩ := A.solution
  let q (x : Phase) : FieldInput := (x,B.w x)
  let g (b : Phase × Spinor) := (q b.1,b.2)
  have hg : Tendsto g (𝓝 0) (𝓝 0) := by
    have ht : Tendsto B.w (𝓝 0) (𝓝 0) := by
      have h := (B.graph_analytic 0 (Metric.mem_ball_self B.positive)).continuousAt.tendsto
      rwa [B.graph_zero] at h
    have hq : Tendsto q (𝓝 0) (𝓝 0) := tendsto_id.prodMk_nhds ht
    have hx : Tendsto (Prod.fst : Phase × Spinor → Phase) (𝓝 0) (𝓝 0) :=
      continuous_fst.continuousAt
    have hu : Tendsto (Prod.snd : Phase × Spinor → Spinor) (𝓝 0) (𝓝 0) :=
      continuous_snd.continuousAt
    exact (hq.comp hx).prodMk_nhds hu
  have hwg : Tendsto (fun b => (b,w (g b))) (𝓝 0) (𝓝 0) := by
    have ht := hwa.continuousAt.tendsto
    rw [hw] at ht
    exact tendsto_id.prodMk_nhds (ht.comp hg)
  obtain ⟨ρ,hρ,h⟩ := Metric.eventually_nhds_iff.mp
    ((hg.eventually hpauli).and (hwg.eventually (A.strong_identity B)))
  refine ⟨ρ,hρ,fun z hz => ?_⟩
  let x := coordinates 2 (energyData c z)
  have hx : ‖x‖ < ρ := (coordinates_norm_le_xNorm hz.1).trans_lt hz.2
  apply cone_nonnegative A (q := q x)
  filter_upwards [Metric.ball_mem_nhds (0 : Spinor) hρ] with u hu
  have hxu : dist (x,u) 0 < ρ := by
    rw [Metric.mem_ball,dist_zero_right] at hu
    rw [dist_zero_right,Prod.norm_def]
    exact max_lt hx hu
  exact ⟨w (g (x,u)), (h hxu).1, (h hxu).2 z rfl⟩

/-- An order-two ball, chosen before the datum, suffices for the
energy-momentum cone. The datum may have arbitrary spatial translation. -/
theorem stationary_cone (c : Constants) :
    ∃ ρ > (0 : ℝ), ∀ {z : Amp}, inBall ρ z → ‖flux z‖ ≤ (einsteinStationary c).E z := by
  obtain ⟨F,hF,h0,hF2⟩ := cone_frame c
  let B := einsteinStationary c
  obtain ⟨ρ,hρ,hlabel⟩ := cone_strong_labels ⟨F,hF,h0,hF2⟩ B
  refine ⟨min ρ B.radius,lt_min hρ B.positive,fun {_} h =>
    cone_energy_density B (min_le_right _ _) ?_ h⟩
  exact fun z hz => hlabel z ⟨hz.1,hz.2.trans_le (min_le_left _ _)⟩

end QG.Scalar.Dynamics.Radiation
