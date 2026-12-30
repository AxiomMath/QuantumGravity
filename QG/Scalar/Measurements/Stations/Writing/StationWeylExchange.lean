import QG.Scalar.Measurements.Stations.Writing.StationWeylCutAxis
import QG.Scalar.Measurements.Stations.Writing.StationWeylProjection
import QG.Scalar.Measurements.Stations.Writing.StationWeylPlane
import QG.Scalar.Measurements.Stations.Writing.StationWeylRetune
import QG.Scalar.Measurements.Stations.Writing.StationCountReached

/-! Occupation cost of an actual sharp exchange with the two total-number cuts. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Witness QG.Recognition
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open Canonical.StationFlags
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open private physicalWeyl_eq from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
open private stationOrdinaryLift_op from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι Key : Type} {lab : Apparatus x} {T : OscFrame w ι}
  {R : Columns lab.equipment (StationNumberLabel ι Key)}
  {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H}
  {G : ℝ → AxisIndex ↥I → Amp}

private theorem stationWeyl_physical {g : Amp} (hg : Amplitude g) :
    stationWeyl (originalSectors x) lab.split g =
      lab.split.left.pull (unitaryOp (x.F.D g)) := by
  rw [physicalWeyl_eq x.F hg]
  rfl

/-- The incoming and outgoing port projections are the two literal cuts.
In particular the cost is uniform over all equipment inputs. -/
theorem stationWeylExchange (S : Sectors x.H) (hS : x.F = S.fock c.hbar)
    (D : Return lab T I G) (hF : Sharp lab T R I key F)
    (e : lab.equipment.E) (he : ‖e‖ = 1)
    (hG : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    {M : ℝ} (hM : 0 ≤ M) (hSize : ∀ j, normAmp (G 0 j) ≤ M)
    (cap : ℕ) {A : Op lab.H} (hA : IsSelfAdjoint A)
    (ha : ∀ a b y u v, let z := lab.split.pair (T.V a u) (R.V (b,y) v)
      A z = if (∑ j ∈ I, a j) ≤ cap ∧ (∑ j ∈ I, b j) ≤ cap then F z else 0) :
    StationWeylCost (originalSectors x) lab.split (pullOp D.identify A)
      (2*(Fintype.card (AxisIndex ↥I):ℝ)*M*(4*((cap:ℝ)+1)^2)) := by
  let P := stationColumnProjection R {b | (∑ j ∈ I, b.1 j) ≤ cap}
  obtain ⟨hn,hp,hEq⟩ := stationWeylProjection D hF cap A ha
  apply stationWeylPlane _ _ _ hG hM hSize _ (by positivity)
  · intro r hr hOrth
    have h := stationPrefixReturned_residual_commutes S hS D
      (stationSharp_commutes_field hF) e he hG hr hOrth 1
    rw [stationOrdinaryLift_op,one_smul] at h
    rw [stationWeyl_physical hr,hEq]
    have hP := Records.split_commute lab.split (unitaryOp (x.F.D r)) P
    exact (hP.mul_right h).mul_right hP
  · intro j t v
    have hAdj : IsSelfAdjoint (pullOp D.identify A) := by
      rw [pullOp, ← show (unitaryOp D.identify).adjoint = unitaryOp D.identify.symm
        from D.identify.adjoint_eq_symm]
      exact hA.adjoint_conj (unitaryOp D.identify)
    rw [stationWeyl_physical (Fields.line_valid (stationAxis_valid hG j) t)]
    exact stationWeylCutAxis S hS D (stationSharpColumns_of_sharp hF) hG cap P _
      hAdj hn hp hEq j t v

end QG.Scalar.Measurements.Stations
