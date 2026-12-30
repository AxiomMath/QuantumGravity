import QG.Scalar.Scattering.Transport.FieldCountGroup
import QG.Scalar.Scattering.Collision.Generators.FieldOrdinary
import QG.Scalar.Scattering.Transport.FieldTotalRadial
import QG.Scalar.Scattering.LowerClock.LowerClockTotalFlow

/-! The total lower generator on finite field families. Its one-step
part has a uniform local exponential approximation. The entire ordinary
part is a bounded perturbation at the same energy. -/

noncomputable section
open Filter Set
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass
open Canonical.LowerClock (totalRadial totalAction)
open private lowerClock_baseCountAction lowerClock_anti lowerClock_baseCompression
  lowerClock_installedBounds lowerClock_baseCompression_eq
  FullCollisionCoreBounds.lowerClock_totalAction_full_eq
  from QG.Scalar.Scattering.LowerClock.LowerClockTotalFlow

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : Cutoff} {w : ℕ → Option ℝ} {B : ℝ} {out : Bool}

private theorem fieldLower_radial (T : Carrier x ϑ w) (B : ℝ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (totalRadial T B) := by
  have hp := fieldFamilies_low x B out
  exact (hp.mul (fieldTotalRadial T out)).mul hp

private theorem fieldLower_anti (T : Carrier x ϑ w) (B : ℝ) {K : Op x.H}
    (hK : FieldAction out (fieldFamilies x) (fieldFamilies x) K) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (lowerClock_anti (totalRadial T B) K) := by
  have hd := fieldLower_radial T B out
  exact ((hd.mul hK).add (hK.mul hd)).smul _

namespace FullCollisionCoreBounds
attribute [local irreducible] fullSignedRealization
variable (h : FullCollisionCoreBounds p A)
set_option maxHeartbeats 650000

theorem fieldLowerBase (T : Carrier h.fullSignedRealization ϑ w) (hT : star T.op = -T.op)
    (hB : 0 ≤ B) (out : Bool) :
    FieldContinuous h.fullSignedRealization out (h.lowerClockBaseGroup T hT B) ∧
      ∀ s, FieldAction out (fieldFamilies h.fullSignedRealization) (fieldFamilies h.fullSignedRealization)
        (unitaryOp ((h.lowerClockBaseGroup T hT B).U s)) := by
  let Z := lowerClock_baseCountAction (lowerClock_installedBounds h).baseOneStepLift T hT B
  apply fieldCountGroup Z _ (fun _ => rfl) (fun _ => rfl)
  intro N
  exact (fieldLower_anti T B ((lowerClock_installedBounds h).fieldBase ϑ hB N out)).smul (-Complex.I)

theorem fieldLowerTotal (hr : OrdinaryBandReserve h.fullSignedPackets A)
    (hrows : LowerOrdinaryRows h.fullSignedPackets A)
    (T : Carrier h.fullSignedRealization ϑ w) (hT : star T.op = -T.op) (hB : 0 ≤ B) (out : Bool) :
    FieldContinuous h.fullSignedRealization out (h.lowerClockTotalGroup T hT B) ∧
      ∀ s, FieldAction out (fieldFamilies h.fullSignedRealization) (fieldFamilies h.fullSignedRealization)
        (unitaryOp ((h.lowerClockTotalGroup T hT B).U s)) := by
  obtain ⟨hc,hg⟩ := h.fieldLowerBase T hT hB out
  unfold lowerClockTotalGroup
  refine fieldPerturb _ _ _ hc hg ?_
  exact (fieldLower_anti T B ((lowerClock_installedBounds h).fieldOrdinary hr hrows ϑ hB out)).smul (-Complex.I)

/-- On count n the one-step term needs just the next count. Keep the
ordinary operator uncompressed, including arbitrarily large jumps. -/
theorem fieldLowerCore (hr : OrdinaryBandReserve h.fullSignedPackets A)
    (hrows : LowerOrdinaryRows h.fullSignedPackets A) (T : Carrier h.fullSignedRealization ϑ w)
    (hB : 0 ≤ B) (out : Bool) (n : ℕ) :
    ∃ D : Op h.fullSignedRealization.H, FieldAction out (fieldFamilies h.fullSignedRealization) (fieldFamilies h.fullSignedRealization) D ∧
      ∀ u : collisionCoreSubmodule h.fullSignedRealization, finiteCount h.fullSignedRealization n u →
        totalAction h.fullSignedRealization_generator T B u = D u := by
  let D := lowerClock_baseCompression (lowerClock_installedBounds h).baseOneStepLift T B (n+1)
  let R := lowerClock_anti (totalRadial T B) ((lowerClock_installedBounds h).ordinaryBandOperator B)
  have hD : FieldAction out (fieldFamilies h.fullSignedRealization) (fieldFamilies h.fullSignedRealization) D :=
    (fieldLower_anti T B ((lowerClock_installedBounds h).fieldBase ϑ hB (n+1) out)).smul (-Complex.I)
  have hR : FieldAction out (fieldFamilies h.fullSignedRealization) (fieldFamilies h.fullSignedRealization) R :=
    fieldLower_anti T B ((lowerClock_installedBounds h).fieldOrdinary hr hrows ϑ hB out)
  refine ⟨Complex.I • D + R, (hD.smul _).add hR, fun u hu => ?_⟩
  rw [FullCollisionCoreBounds.lowerClock_totalAction_full_eq, add_apply, smul_apply]
  unfold D
  rw [lowerClock_baseCompression_eq _ _ _ _ hu le_rfl, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul]

end FullCollisionCoreBounds

end QG.Scalar.Scattering
