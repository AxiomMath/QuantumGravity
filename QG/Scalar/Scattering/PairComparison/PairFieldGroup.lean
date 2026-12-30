import QG.Scalar.Scattering.UpperClock.Operators.FieldUpperCell
import QG.Scalar.Scattering.Products.FieldLowerTotal
import QG.Scalar.Scattering.PairComparison.PairClockField

/-! Field transport for the one-step upper cell and lower count groups of the pair prescription. -/

noncomputable section

open ContinuousLinearMap

namespace QG.Scalar.Scattering

open ScalarModel Canonical RadialDelay LogMass UpperClock

open private occupationBelow mem_occupationBelow from QG.Scalar.Scattering.PairComparison.PairEvolution
open private countCore mem_countCore from QG.Scalar.Scattering.UpperClock.Operators.UpperCellGroup
open private upperCellBaseCountAction from QG.Scalar.Scattering.UpperClock.Operators.UpperCellSandwich
open private upperCellBaseGroup from QG.Scalar.Scattering.UpperClock.Operators.UpperCellFlow
open private fieldUpperCellSandwich from QG.Scalar.Scattering.UpperClock.Operators.FieldUpperCell
open private fieldLower_anti from QG.Scalar.Scattering.Products.FieldLowerTotal
open private lowerClock_baseCountAction lowerClock_baseCompression lowerClock_baseAction
  lowerClock_baseCompression_eq from QG.Scalar.Scattering.LowerClock.LowerClockTotalFlow

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {ϑ : Cutoff} {w : ℕ → Option ℝ}
  {M : UpperMesh} {d : Design c M} {V : CellReserve.Data x M ϑ} {X : Op x.H} {B : ℝ}

/-- At either field end, the exact pair upper-cell group preserves the field closure. -/
theorem fieldPairUpperCell (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)
    (F : CellFrame.Data x M X) (hc : CompressionCount d V F) (T : Carrier x ϑ w)
    (j : ℕ) (out : Bool)
    (hD : FieldAction out (fieldFamilies x) (fieldFamilies x) (compress d V F j))
    (hDa : FieldAction out (fieldFamilies x) (fieldFamilies x) (compress d V F j).adjoint)
    (s : ℝ) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (unitaryOp ((upperCellBaseGroup (pairOneStepCollisionLift p A hA)
        F hc T (carrier_star_eq_neg T) j).U s)) := by
  let L := pairOneStepCollisionLift p A hA
  let Z := upperCellBaseCountAction L F hc T (carrier_star_eq_neg T) j
  let G := upperCellBaseGroup L F hc T (carrier_star_eq_neg T) j
  have hE : 0 ≤ c.mass * M.edge (j + 1) := by
    have he := M.ordered.monotone (Nat.zero_le (j + 1))
    rw [M.first] at he
    exact mul_nonneg (Real.sqrt_nonneg _) (M.low.le.trans he)
  have hcore (n : ℕ) : Z.core n = occupationBelow x n := by
    ext v
    change v ∈ countCore x n ↔ v ∈ occupationBelow x n
    exact (mem_countCore x n v).trans (mem_occupationBelow n v).symm
  have hcut (N : ℕ) : FieldAction out (fieldFamilies x) (fieldFamilies x) (Z.compression N) :=
    fieldUpperCellSandwich F T j out hD hDa (fieldPairCompression p A hA ϑ hE N out)
  exact (fieldCountGroup Z G (fun _ => rfl) hcore out hcut).2 s

private theorem fieldPairLowerCompression (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) (T : Carrier x ϑ w) (hB : 0 ≤ B) (out : Bool) (N : ℕ) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (lowerClock_baseCompression (pairOneStepCollisionLift p A hA) T B N) :=
  (fieldLower_anti T B (fieldPairCompression p A hA ϑ hB N out)).smul (-Complex.I)

/-- The lower pair count group is continuous on field families and acts on their closure. -/
theorem fieldPairLowerBase (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)
    (T : Carrier x ϑ w) (hT : star T.op = -T.op) (hB : 0 ≤ B) (G : BoundedInteraction.Group x.H)
    (he : ∀ s, G.U s =
      (lowerClock_baseCountAction (pairOneStepCollisionLift p A hA) T hT B).unitaryGroup s)
    (out : Bool) :
    FieldContinuous x out G ∧ ∀ s,
      FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (G.U s)) := by
  let Z := lowerClock_baseCountAction (pairOneStepCollisionLift p A hA) T hT B
  exact fieldCountGroup Z G he (fun _ => rfl) out (fieldPairLowerCompression p A hA T hB out)

/-- On inputs through count `n`, the next bounded compression gives the exact lower pair action. -/
theorem fieldPairLowerCore (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)
    (T : Carrier x ϑ w) (hB : 0 ≤ B) (out : Bool) (n : ℕ) :
    ∃ D : Op x.H, FieldAction out (fieldFamilies x) (fieldFamilies x) D ∧
      ∀ u : collisionCoreSubmodule x, finiteCount x n u →
        lowerClock_baseAction (pairOneStepCollisionLift p A hA) T B u = D u := by
  refine ⟨Complex.I • lowerClock_baseCompression (pairOneStepCollisionLift p A hA) T B (n + 1),
    (fieldPairLowerCompression p A hA T hB out (n + 1)).smul Complex.I, fun u hu => ?_⟩
  rw [smul_apply, lowerClock_baseCompression_eq _ _ _ _ hu le_rfl, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul]

end QG.Scalar.Scattering
