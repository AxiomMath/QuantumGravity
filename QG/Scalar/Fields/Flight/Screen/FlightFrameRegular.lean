import QG.Scalar.Fields.Flight.Columns.FlightFrameEntrance
import QG.Scalar.Measurements.Survey.Rim.SeedInteriorJets

noncomputable section

open Set Metric
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical Canonical.BH.RegularFlow Canonical.TangentBuffer
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingSecantExtension QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart

theorem flight_frame_regular {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    (B : SeedBox e hχ b τ center) :
    let U := (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ Ioo (-τ) τ
    let f := fun q : Param × ℝ => e.flow (energyData c (B.z q.1)) q.2
    (∀ q ∈ U, inBall e.radius (f q) ∧ SmoothEnergy (f q)) ∧
    ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ f) U := by

  intro U f
  let V := B.V ∩ {θ : Param | 0 < θ.1}
  have hV : IsOpen V := B.opened.inter (isOpen_lt continuous_const continuous_fst)
  have hSeed := seed_smooth_on c χ V (fun _ hθ => hθ.2)
  have hFamily : SmoothFamily (fun θ => energyData c (B.z θ)) V := by
    refine ⟨fun θ hθ => ?_, fun m => (hSeed.2 m).congr ?_⟩
    · change SmoothEnergy (energyData c (B.z θ))
      rw [B.label θ hθ.1]
      exact hSeed.1 θ hθ
    · intro θ hθ
      simp only [Function.comp_apply, B.label θ hθ.1]
  have hPoint (q : Param × ℝ) (hq : q ∈ U) :
      (inBall e.radius (f q) ∧ SmoothEnergy (f q)) ∧
      ∀ m, ContDiffAt ℝ ∞ (coordinates m ∘ f) q := by
    have hSlab : q.2 ∈ (B.D q.1).slab := (B.slab q.1).symm ▸ hq.2
    obtain ⟨δ, hδ, _, hSize, hTime⟩ := diamond_regular_date hSlab
    have hStart : Canonical.restart e [(B.z q.1, 0)] 0 = energyData c (B.z q.1) := by
      simp [Canonical.restart, Canonical.follow]
    obtain ⟨N⟩ := familyBuffer e hV hq.1 hFamily (hStart ▸ hSize) hδ
    have hDate := N.publicTime hTime
    obtain ⟨hBall, hSmooth, _⟩ :=
      (N.equation q.1 N.centre).2.2.1.2 q.2 (Ioo_subset_Icc_self hDate)
    refine ⟨⟨hBall, hSmooth⟩, fun m => ?_⟩
    exact (N.planes m).contDiffAt ((N.openDomain.prod isOpen_Ioo).mem_nhds ⟨N.centre, hDate⟩)
  exact ⟨fun q hq => (hPoint q hq).1, fun m q hq => ((hPoint q hq).2 m).contDiffWithinAt⟩

end QG.Scalar.Fields
