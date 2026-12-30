import QG.Scalar.Fields.Transfers.MovingHardSpectatorFockSum
import QG.Scalar.Integration.SlowRows.RegisteredOrderedGuardFit

/-! Mixed Cartesian collision terms on the actual registered Fock carrier. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Integration

open ScalarModel Boson Removal Recognition Canonical.LogMass
open Fields Scattering Canonical.CellFrame
/-- The installed scalar multiplies the full block. The hard lists may select a proper
subset of the participating slots on either side. -/
structure RegisteredMixedCollisionRow (c : Constants) where
  incoming : ℕ
  outgoing : ℕ
  spectators : ℕ
  inHard : Finset (Fin (incoming+2))
  outHard : Finset (Fin (outgoing+1))
  inNonempty : inHard.Nonempty
  outNonempty : outHard.Nonempty
  radius : ℝ
  coefficient : ℂ
  spectatorWeight : Modes spectators → ℝ
  measurableWeight : Measurable spectatorWeight
  supportRadius : ℝ
  supportRadius_nonneg : 0 ≤ supportRadius
  kernelBound : ℝ
  kernel : Spins (outgoing+1) → Spins (incoming+2) → Shell (outgoing+1) × Shell (incoming+2) → ℂ
  measurableKernel : ∀ d e, Measurable (kernel d e)
  boundKernel : ∀ d e z, ‖kernel d e z‖ ≤ kernelBound
  supportKernel : ∀ d e {z}, kernel d e z ≠ 0 →
    (∀ i, ‖z.1 i‖ ≤ supportRadius) ∧ (∀ i, ‖z.2 i‖ ≤ supportRadius)

namespace RegisteredMixedCollisionRow

variable {c : Constants} (R : RegisteredMixedCollisionRow c)

private def cartesian :
    HardSpectatorL2 (R.incoming+1) R.spectators →L[ℂ] HardSpectatorL2 R.outgoing R.spectators :=
  hardSpectatorCartesianRow c R.measurableWeight R.supportRadius_nonneg
    R.measurableKernel R.boundKernel R.supportKernel

def operator {H : Hilbert} (F : Fock H c.hbar) : Op H :=
  R.coefficient • hardMixedCollisionBlock F R.radius R.inHard R.outHard R.cartesian

/-- Both signed limits hold for every incident vector on the realized
Fock carrier. -/
theorem decays {x : Realized c} (ϑ : Cutoff) : decaysOnFree x (R.operator x.F) := by
  intro out v
  have hend : (times out : Filter ℝ) ≤ cocompact ℝ := by
    cases out
    · exact atBot_le_cocompact
    · exact atTop_le_cocompact
  have h := (hardMixedCollisionBlock_decay c x.F R.measurableWeight R.supportRadius_nonneg
    R.measurableKernel R.boundKernel R.supportKernel R.radius
    ϑ R.inHard R.outHard v).mono_left hend
  simpa only [operator, cartesian, smul_apply, smul_zero, times] using h.const_smul R.coefficient

/-- The mixed shift and Cartesian row preserve the full spatial event. -/
theorem momentum {H : Hilbert} (F : Fock H c.hbar) {B : Set Space3} (hB : MeasurableSet B) :
    Commute (R.operator F) (F.charge.P (Prod.snd ⁻¹' B)) :=
  (hardMixedCollisionBlock_momentum hB c F R.measurableWeight R.supportRadius_nonneg
    R.measurableKernel R.boundKernel R.supportKernel R.radius R.inHard R.outHard
    R.inNonempty R.outNonempty).smul_left _

/-- The exact labelled occupations survive both mixed spectator averages
and the screened physical compression. -/
theorem count {H : Hilbert} (F : Fock H c.hbar) :
    F.number.P {((R.outgoing+1+R.spectators : ℕ) : ℝ)} * R.operator F = R.operator F ∧
    R.operator F * F.number.P {((R.incoming+2+R.spectators : ℕ) : ℝ)} = R.operator F := by
  let T := (hardMixedSeparatedProduct R.outHard R.radius).comp
    (R.cartesian.comp (hardMixedSeparatedProduct R.inHard R.radius))
  have h := hardFockCollision_count F T
  have hO : F.number.P {((R.outgoing+1+R.spectators : ℕ) : ℝ)} * hardFockCollision F T =
      hardFockCollision F T := h.1
  have hI : hardFockCollision F T * F.number.P {((R.incoming+2+R.spectators : ℕ) : ℝ)} =
      hardFockCollision F T := h.2
  let k : ℂ := ↑(Real.sqrt (((R.inHard.card+R.spectators).choose R.inHard.card : ℝ) *
    ((R.outHard.card+R.spectators).choose R.outHard.card : ℝ)))
  change _ * (R.coefficient • (k • hardFockCollision F T)) =
    (R.coefficient • (k • hardFockCollision F T)) ∧
    (R.coefficient • (k • hardFockCollision F T)) * _ =
    (R.coefficient • (k • hardFockCollision F T))
  simp only [mul_smul_comm, smul_mul_assoc, hO, hI, and_self]

end RegisteredMixedCollisionRow

end QG.Scalar.Integration
