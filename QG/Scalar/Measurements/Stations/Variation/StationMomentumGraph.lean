import QG.Scalar.Measurements.Stations.Variation.StationMomentumConstraint
import QG.Scalar.Measurements.Stations.Variation.StationMomentumSeed
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSecantExtension

/-! Initial chart and spatial end of the actual conformal coefficient,
including the boundary of the prescribed prior. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.BH.RegularFlow Geometry.Dirichlet
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {p : Param}

theorem stationMomentum_initial {z : Label} (D : Canonical.Null.Diamond e b z) :
    inBall e.radius (energyData c z) := by
  have h0 : (0 : ℝ) ∈ D.slab := D.regular.2.1 ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩
  obtain ⟨δ,hδ,hs,hsize,ht⟩ := diamond_regular_date h0
  rw [show Canonical.restart e [(z,0)] 0 = energyData c z by
    simp [Canonical.restart, Canonical.follow]] at hs hsize
  have h := (e.evolution _ δ hs hsize hδ).1
  exact (Canonical.RegularSlices.inBall_congr h.1).mp
    (h.2 0 (abs_le.mp ht)).1

/-- The seed graph is differentiable through the closed ball. Each
coefficient is strictly positive on space and tends to one at infinity. -/
theorem SeedBox.momentumGraph (B : SeedBox e hχ b τ p) (E : StationaryEnergy c)
    (hRadius : e.radius ≤ E.radius) :
    let y := fun θ => energyData c (B.z θ)
    let a := fun θ => E.w (coordinates 2 (y θ))
    let k := fun θ x => 1 + (E.lift (y θ)).1.1 x
    ∀ θ ∈ closedBall p B.r, Seed c χ θ (B.z θ) ∧ inBall E.radius (y θ) ∧
      ContDiffAt ℝ 1 a θ ∧ (∀ n : ℕ, ContDiff ℝ n (E.lift (y θ)).1.1) ∧
      (∀ x, 0 < k θ x) ∧ Tendsto (k θ) (Bornology.cobounded Space3) (𝓝 1) := by
  intro y a k θ hθ
  have hb := stationMomentum_initial (B.D θ)
  have hy : inBall E.radius (y θ) := ⟨hb.1,hb.2.trans_le hRadius⟩
  obtain ⟨_,hz,_⟩ := B.raw θ (B.covers hθ)
  have hS : Canonical.Energy.Stationary c (y θ) 0 (E.lift (y θ)) :=
    (E.constrained _ hy (Canonical.CarrierLabels.smoothLabels c _)).1
  obtain ⟨hReg,hEnd,_⟩ := hS.regular (E.lift (y θ)).1.1 (by simp [auxFields])
  have hPos (u : Space3) : 0 < k θ u := by
    have h := (hS.margins u).1.2 (x := Finsupp.single (0 : Axis) (1 : ℝ)) (by simp)
    rw [show spatialMetric c (y θ) (E.lift (y θ)) = _ from
      stationMomentum_metric hz (E.lift (y θ))] at h
    simpa [Matrix.smul_apply,k] using h
  refine ⟨hz,hy,?_,hReg,hPos,?_⟩
  · let O : Set Param := {v | 0 < v.1}
    let Y (v : Param) := energyData c (QG.Scalar.Laboratory.PilotGrazingAmbient.seedLabel c χ v)
    have hO : IsOpen O := isOpen_lt continuous_const continuous_fst
    have hDist := mem_closedBall.mp hθ
    rw [Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le] at hDist
    have hθ₀ : θ ∈ O := show 0 < θ.1 by linarith only [hDist.1.1,B.positive.2.1]
    have hY : Canonical.TangentBuffer.SmoothFamily Y O :=
      QG.Scalar.Laboratory.PilotGrazingSecantExtension.seed_smooth_on c χ O (fun _ h => h)
    have hNear : coordinates 2 ∘ y =ᶠ[𝓝 θ] coordinates 2 ∘ Y := by
      filter_upwards [B.opened.mem_nhds (B.covers hθ)] with v hv
      simp only [Function.comp_apply,y,Y,B.label v hv]
    have hc : ContDiffAt ℝ 1 (coordinates 2 ∘ y) θ :=
      (((hY.2 2).contDiffAt (hO.mem_nhds hθ₀)).of_le (by simp)).congr_of_eventuallyEq hNear
    exact (E.graph_analytic _ (Fields.reading_coordinates_ball E hy)).contDiffAt.comp θ hc
  · simpa only [k,add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add hEnd

end QG.Scalar.Measurements.Stations
