import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficient
import QG.Scalar.Geometry.Dirichlet.FourierTest
import QG.Scalar.Geometry.Flow.TangentLaws
import QG.Scalar.Geometry.Dirichlet.PerturbJet

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped ContDiff BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
  {f g : E → Function3}

open private translated_family_coordinates from QG.Scalar.Fields.Peierls.WaitChartFamily
open private tangent_vectorField_smooth from QG.Scalar.Geometry.Flow.TangentLaws

theorem flight_frame_source_coefficient {c : Constants} (B : StationaryEnergy c) (hI : IsOpen I)
    {y : E → Amp} (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hcoords : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) :
    (∀ q : AuxiliarySlot,
      FlightFrameCoefficient I (fun t => auxiliarySlot (B.lift (y t)) q)) ∧
    ∀ i : Component, FlightFrameCoefficient I (fun t => position (y t) i) ∧
      FlightFrameCoefficient I (fun t => velocity (y t) i) := by
  have hPosition {z : E → Amp} (hz : ∀ t ∈ I, SmoothEnergy (z t))
      (hzcoords : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ z) I) (i : Component) :
      FlightFrameCoefficient I (fun t => position (z t) i) := by
    let C (p : E × Space3) := coordinates 2 (DS.translate (-p.2) (z p.1))
    have hC : ContDiffOn ℝ ∞ C (I ×ˢ univ) := translated_family_coordinates hz hzcoords 2
    refine ⟨fun p => positionInput i (C p), ?_, ?_⟩
    · intro p hp
      have hU : IsOpen (I ×ˢ (univ : Set Space3)) := hI.prod isOpen_univ
      have hAt := hC.contDiffAt (hU.mem_nhds hp)
      exact ((positionInput i).contDiff.contDiffAt.comp p hAt).contDiffWithinAt
    · intro t ht x r
      change scalarDerivativeBCF [] (by simp)
        (positionInput i (coordinates 2 (DS.translate (-x) (z t)))) r = _
      rw [positionInput_apply (smoothEnergy_translate (hz t ht) (-x)), position_translate_neg]
  have hSmooth : ∀ t ∈ I, SmoothEnergy (y t) := fun t ht => (hy t ht).2
  refine ⟨?_, ?_⟩
  · intro q
    let C (p : E × Space3) := coordinates 2 (DS.translate (-p.2) (y p.1))
    have hC : ContDiffOn ℝ ∞ C (I ×ˢ univ) := translated_family_coordinates hSmooth hcoords 2
    have hCB : MapsTo C (I ×ˢ univ) (Metric.ball 0 B.radius) := by
      intro p hp
      apply reading_coordinates_ball B
      exact ⟨X_translate (hy p.1 hp.1).1.1 _, by rw [xNorm_translate]; exact (hy p.1 hp.1).1.2⟩
    have hW : ContDiffOn ℝ ∞ B.w (Metric.ball 0 B.radius) :=
      fun z hz => (B.graph_analytic z hz).contDiffAt.contDiffWithinAt
    refine ⟨fun p => slot q (B.w (C p)), (slot q).contDiff.comp_contDiffOn (hW.comp hC hCB), ?_⟩
    intro t ht x r
    change scalarDerivativeBCF [] (by simp)
      (slot q (B.w (coordinates 2 (DS.translate (-x) (y t))))) r = _
    rw [B.graph_translate (hy t ht).1 x, ← congrFun (auxiliarySlot_realizeAux _ q) r]
    exact auxiliarySlot_realizeAux_shift x r _ q
  · have hv : ∀ t ∈ I, SmoothEnergy (vectorField (y t)) :=
      fun t ht => tangent_vectorField_smooth (hSmooth t ht)
    have hvcoords : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ fun t => vectorField (y t)) I := by
      intro m
      exact (scaleHamiltonian.contDiff.comp_contDiffOn (hcoords (m + 1))).congr
        (fun t ht => coordinates_vectorField (hSmooth t ht (m + 1)))
    intro i
    refine ⟨hPosition hSmooth hcoords i, ?_⟩
    simpa only [position_vectorField] using hPosition hv hvcoords i

end QG.Scalar.Fields
