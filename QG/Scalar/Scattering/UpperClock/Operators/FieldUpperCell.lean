import QG.Scalar.Scattering.Transport.FieldCountGroup
import QG.Scalar.Scattering.Collision.Generators.FieldOrdinary
import QG.Scalar.Scattering.Transport.FieldTotalRadial
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellFlow

/-! Field action of the exact upper-cell group with its bounded ordinary term. -/

noncomputable section
open ContinuousLinearMap

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical RadialDelay LogMass UpperClock

open private occupationBelow mem_occupationBelow from QG.Scalar.Scattering.PairComparison.PairEvolution
open private countCore mem_countCore from QG.Scalar.Scattering.UpperClock.Operators.UpperCellGroup
open private upperCellInput upperCellSandwich upperCellSandwich_selfAdjoint upperCellBaseCountAction
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCellSandwich
open private upperCellBaseGroup upperCellBoundedOrdinary from QG.Scalar.Scattering.UpperClock.Operators.UpperCellFlow
open private lowerClock_installedBounds from QG.Scalar.Scattering.LowerClock.LowerClockTotalFlow

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff} {width : ℕ → Option ℝ}
  {d : Design c M} {p : Packets x} {A : CollisionData}
set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem fieldUpperCellSandwich {V : CellReserve.Data x M ϑ} {X : Op x.H}
    (F : CellFrame.Data x M X) (T : Carrier x ϑ width) (j : ℕ) (out : Bool) {K : Op x.H}
    (hD : FieldAction out (fieldFamilies x) (fieldFamilies x) (compress d V F j))
    (hDa : FieldAction out (fieldFamilies x) (fieldFamilies x) (compress d V F j).adjoint)
    (hK : FieldAction out (fieldFamilies x) (fieldFamilies x) K) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (upperCellSandwich (upperCellInput (d := d) (V := V) F j) (cellRadial (M := M) T j) K) := by
  have hP : FieldAction out (fieldFamilies x) (fieldFamilies x) (cellProjection x M j) :=
    fieldFamilies_energy x (cellEvent_measurable c M j) out
  have hJ : FieldAction out (fieldFamilies x) (fieldFamilies x) (upperCellInput (d := d) (V := V) F j) :=
    hD.mul hP
  have hJa : FieldAction out (fieldFamilies x) (fieldFamilies x)
      (upperCellInput (d := d) (V := V) F j).adjoint := by
    rw [upperCellInput, show (compress d V F j * cellProjection x M j).adjoint =
      (cellProjection x M j).adjoint * (compress d V F j).adjoint from adjoint_comp _ _,
      (cellProjection_selfAdjoint x M j).adjoint_eq]
    exact hP.mul hDa
  have hR : FieldAction out (fieldFamilies x) (fieldFamilies x) (cellRadial (M := M) T j) :=
    (hP.mul (fieldTotalRadial T out)).mul hP
  exact ((hJa.mul ((hR.mul hK).add (hK.mul hR))).mul hJ).smul _

namespace FullCollisionCoreBounds
attribute [local irreducible] fullSignedRealization

/-- At either field end and each signed flow time, the installed upper cell
preserves the field closure if the actual compression and its adjoint do. -/
theorem fieldUpperCell (h : FullCollisionCoreBounds p A)
    {V : CellReserve.Data h.fullSignedRealization M ϑ} {X : Op h.fullSignedRealization.H}
    (F : CellFrame.Data h.fullSignedRealization M X) (hc : CompressionCount d V F)
    (T : Carrier h.fullSignedRealization ϑ width) (j : ℕ)
    (hr : OrdinaryBandReserve h.fullSignedPackets A) (hrows : LowerOrdinaryRows h.fullSignedPackets A)
    (out : Bool)
    (hD : FieldAction out (fieldFamilies h.fullSignedRealization) (fieldFamilies h.fullSignedRealization)
      (compress d V F j))
    (hDa : FieldAction out (fieldFamilies h.fullSignedRealization) (fieldFamilies h.fullSignedRealization)
      (compress d V F j).adjoint) (s : ℝ) :
    FieldAction out (fieldFamilies h.fullSignedRealization) (fieldFamilies h.fullSignedRealization)
      (unitaryOp ((upperFullCellGroup h F hc T j).U s)) := by
  let y := h.fullSignedRealization
  let H := lowerClock_installedBounds h
  let Z := upperCellBaseCountAction H.baseOneStepLift F hc T (carrier_star_eq_neg T) j
  let G := upperCellBaseGroup H.baseOneStepLift F hc T (carrier_star_eq_neg T) j
  have hE : 0 ≤ c.mass * M.edge (j+1) := by
    have he := M.ordered.monotone (Nat.zero_le (j+1))
    rw [M.first] at he
    exact mul_nonneg (Real.sqrt_nonneg _) (M.low.le.trans he)
  have hcore (n : ℕ) : Z.core n = occupationBelow y n := by
    ext v
    change v ∈ countCore y n ↔ v ∈ occupationBelow y n
    exact (mem_countCore y n v).trans (mem_occupationBelow n v).symm
  have hcut (N : ℕ) : FieldAction out (fieldFamilies y) (fieldFamilies y) (Z.compression N) :=
    fieldUpperCellSandwich F T j out hD hDa (H.fieldBase ϑ hE N out)
  obtain ⟨hcont, hG⟩ := fieldCountGroup Z G (fun _ => rfl) hcore out hcut
  have hB : FieldAction out (fieldFamilies y) (fieldFamilies y)
      (upperCellBoundedOrdinary (d := d) (V := V) H F T j) :=
    fieldUpperCellSandwich F T j out hD hDa (H.fieldOrdinary hr hrows ϑ hE out)
  exact (fieldPerturb G _ (upperCellSandwich_selfAdjoint
    (cellRadial_skew T j (carrier_star_eq_neg T)) (H.ordinaryBandOperator_selfAdjoint _))
    hcont hG hB).2 s

end FullCollisionCoreBounds

end QG.Scalar.Scattering
