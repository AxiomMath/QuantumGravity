import QG.Scalar.Fields.Flight.Instruments.FlightPlaneCommute
import QG.Scalar.Fields.Flight.Instruments.FlightPlaneIdle
import QG.Scalar.Fields.Flight.Instruments.FlightAxesLimit
import QG.Scalar.Fields.Operators.PlaneAxes
import QG.Scalar.Fields.Operators.Reindex
import QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
import QG.Scalar.Measurements.Stations.Writing.StationCopyChange

/-! Extension of strong Weyl comparisons to the full bounded local
algebra of a finite canonical frame with equipment. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Approximation Recognition Witness Boson
open Canonical.StationFlags QG.Scalar.Measurements.Stations
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open private physicalWeyl_eq from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The same nearby contractions commute exactly with all matrices on
the given axes and the equipment, even if the matrices vary with n. -/
theorem flight_fixed_matrix {c : Constants} {x : Realized c}
    {K Y : Hilbert} (J : Split x.H K Y) {ι : Type} [Fintype ι]
    (f : AxisIndex ι → Amp)
    (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    (U : ℕ → Op Y) (hu : ∀ n, ‖U n‖ ≤ 1)
    (he : ∀ n X, Commute (U n) (J.right.pull X))
    (hw : ∀ j (t : ℝ) v,
      let W := J.left.pull (unitaryOp (x.F.D (t • f j)))
      Tendsto (fun n => U n (W v) - W (U n v)) atTop (𝓝 0)) :
    ∃ V : ℕ → Op Y, (∀ n, ‖V n‖ ≤ 1) ∧
      (∀ n A, StationMatrixOn J f A → Commute (V n) A) ∧
      ∀ v, Tendsto (fun n => U n v - V n v) atTop (𝓝 0) := by
  let e := (Fintype.equivFin ι).symm
  let q := fun i => f (e i,false)
  let p := fun i => f (e i,true)
  have h : Shift q p := shift_reindex e hf
  obtain ⟨B,hB⟩ := flight_plane_idle J (ordinaryPlane (originalSectors x) h)
  have hq (j : Fin (Fintype.card ι)) (t : ℝ) :
      unitaryOp (B.W (WithLp.toLp 2 (EuclideanSpace.single j t, 0))) =
        J.left.pull (unitaryOp (x.F.D (t • f (e j,false)))) := by
    rw [hB,physicalWeyl_eq x.F (line_valid (h.1 j).1 t)]
    change J.left.pull (unitaryOp ((originalSectors x).displacement
      (planeAmp q p (WithLp.toLp 2 (EuclideanSpace.single j t, 0))))) = _
    rw [planeAmp_q_axis]
    rfl
  have hp (j : Fin (Fintype.card ι)) (t : ℝ) :
      unitaryOp (B.W (WithLp.toLp 2 (0, EuclideanSpace.single j t))) =
        J.left.pull (unitaryOp (x.F.D (t • f (e j,true)))) := by
    rw [hB,physicalWeyl_eq x.F (line_valid (h.1 j).2 t)]
    change J.left.pull (unitaryOp ((originalSectors x).displacement
      (planeAmp q p (WithLp.toLp 2 (0, EuclideanSpace.single j t))))) = _
    rw [planeAmp_p_axis]
    rfl
  have hW : ∀ z v, Tendsto (fun n => U n (B.W z v) - B.W z (U n v)) atTop (𝓝 0) := by
    apply flight_axes_limit B U
    · intro j t v z
      change Tendsto (fun n => U n (unitaryOp (B.W z) v) - unitaryOp (B.W z) (U n v)) _ _
      rw [hq]
      exact hw (e j,false) t v
    · intro j t v z
      change Tendsto (fun n => U n (unitaryOp (B.W z) v) - unitaryOp (B.W z) (U n v)) _ _
      rw [hp]
      exact hw (e j,true) t v
  obtain ⟨V,hV,hLines,hEquip,hClose⟩ := flight_plane_commute B U hu hW
  refine ⟨V,hV,?_,hClose⟩
  intro n A ha
  apply ha
  · intro X
    apply Commute.symm
    apply hEquip n _ _ (he n X).symm
    intro z
    rw [hB]
    exact (Records.split_commute J _ _).symm
  rintro ⟨i,b⟩ t
  obtain ⟨j,rfl⟩ := e.surjective i
  cases b
  · rw [← hq]
    exact hLines n _
  · rw [← hp]
    exact hLines n _

end QG.Scalar.Fields
