import QG.Scalar.Fields.Transfers.MovingOrderedWaitSignedRows
import QG.Scalar.Integration.SlowRows.RegisteredPhysicalCollision

/-! The original guards and the measured orientations on their Fock space. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion Canonical.RadialDelay
open QG.Scalar.Integration
open private collisionScale_ge_one collisionSoftCap_nonneg
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPhysicalSum
open private trial_sum_orientations from QG.Scalar.Fields.Transfers.MovingOrderedWaitCountBudget

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {M : UpperMesh} {d : Design c M}
    {a : ℝ} {onset i : ℕ}

/-- The two exterior factors of the exact shell use the same floor on its original Fock
number spectrum. -/
theorem registeredPhysicalCollision_occupation_support
    (Q : RegisteredPhysicalCollisionStage d i) (R : Data x d.windows a onset)
    {zeta : ℝ → ℝ} (hzeta : Measurable zeta) (A : MovingOrderedWaitShell x.H) :
    let T := (Q.installed R hzeta A).interaction (scale i)
    let P := x.F.number.P (Ici (trialOccupationFloor d.windows a i))
    P*T = T ∧ T*P = T :=
  movingOrderedWait_installed_occupation_support x d R.profiles a R.carrierStart i
    Q.measurableRegion Q.softBand Q.softScale_pos R.a_pos.le Finset.univ Q.row Q.taper
    (orderedGuardedShell R zeta hzeta A i) zeta hzeta R.stage_min rfl

/-- Price the two measured orientations of each collision row with both
exterior tapers. The changed counts include soft and hard active legs. -/
theorem movingOrderedWait_physicalCollision_signedRows
    (x : Realized c) (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 ≤ a)
    (start : ℝ) (i : ℕ) {V : Set Space3} (hV : MeasurableSet V)
    (hSoft : V ⊆ movingOrderedWait_softBand (c.hbar/c.mass) (scale i))
    {L : ℝ} (hL : 0 < L) {ι : Type*} (s : Finset ι)
    (rows : ι → MixedCollisionRow (d.windows.stage (scale i)))
    {χ : ℝ → ℝ} (hχ : Measurable χ) {C w : ℝ} (hC : 0 ≤ C) (hχC : ∀ e, |χ e| ≤ C)
    (hWidth : ∀ k ∈ s, |((rows k).m : ℝ)-(rows k).n| ≤ w) :
    let price (A : MixedCollisionRow (d.windows.stage (scale i))) :=
      trialAnnularRowPrice (2*a/L) (A.m+2-A.outputHard.card) (A.n+2-A.inputHard.card) A.price
    SignedCountRows x.F.number
      (movingOrderedWait_physicalPairedCollision x d F a start i hV hSoft hL ha s rows χ)
      w (C^2 * (2 * ∑ k ∈ s, price (rows k))) := by
  intro price
  let row (p : ι × Bool) := if p.2 then (rows p.1).reverse else rows p.1
  let s' := s.product (Finset.univ : Finset Bool)
  let U (p : ι × Bool) := (row p).separatedCountRow x.F hV hSoft
    (collisionScale_ge_one i) (collisionSoftCap_nonneg a hL ha)
  let Z (p : ι × Bool) := movingOrderedWait_collisionSandwich x d F a start i χ (U p)
  have hSum : (∑ p ∈ s', Z p) =
      movingOrderedWait_physicalPairedCollision x d F a start i hV hSoft hL ha s rows χ := by
    dsimp only [s']
    rw [trial_sum_orientations s Z]
    simp only [movingOrderedWait_physicalPairedCollision,movingOrderedWait_separatedCollisionPaired,
      movingOrderedWait_separatedCollisionSum,Z,U,row,
      Bool.false_eq_true,ite_false,ite_true,movingOrderedWait_collisionSandwich,
      Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,mul_add,add_mul]
  have hPrice : (∑ p ∈ s', C^2 * price (rows p.1)) =
      C^2 * (2 * ∑ k ∈ s, price (rows k)) := by
    dsimp only [s']
    rw [trial_sum_orientations s (fun p => C^2 * price (rows p.1))]
    simp only [two_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  rw [← hSum, ← hPrice]
  apply SignedCountRows.sum
  intro p hp
  have hmem := (Finset.mem_product.mp hp).1
  have hw : |((((row p).m : ℤ)-(row p).n : ℤ) : ℝ)| ≤ w := by
    rcases p with ⟨k,b⟩
    cases b
    · simpa only [row,Bool.false_eq_true,ite_false,Int.cast_sub,Int.cast_natCast] using hWidth k hmem
    · simpa only [row,ite_true,MixedCollisionRow.reverse,Int.cast_sub,Int.cast_natCast,abs_sub_comm]
        using hWidth k hmem
  have hn : ‖U p‖ ≤ price (rows p.1) := by
    rcases p with ⟨k,b⟩
    have hF : ‖U (k,false)‖ ≤ price (rows k) := (rows k).separatedCountRow_norm x.F hV hSoft
      (collisionScale_ge_one i) (collisionSoftCap_nonneg a hL ha)
    cases b
    · exact hF
    · have hAdj : (U (k,false)).adjoint = U (k,true) := (rows k).separatedCountRow_reverse
        x.F hV hSoft (collisionScale_ge_one i) (collisionSoftCap_nonneg a hL ha)
      rw [← hAdj, ContinuousLinearMap.adjoint.norm_map]
      exact hF
  have hZ : ‖Z p‖ ≤ C^2 * price (rows p.1) :=
    (movingOrderedWait_collisionSandwich_norm x d F a start i hχ hC hχC (U p)).trans
      (mul_le_mul_of_nonneg_left hn (sq_nonneg _))
  apply SignedCountRows.single (Z p) (((row p).m : ℤ)-(row p).n) hw hZ
  simpa only [Int.cast_sub,Int.cast_natCast] using
    movingOrderedWait_tapered_collision_count_shift x d F a start i (row p) hV hSoft
      (collisionScale_ge_one i) (collisionSoftCap_nonneg a hL ha) hχ hχC

/-- The signed occupation price for both orientations of the selected
collision, including its two exterior tapers. -/
def registeredPhysicalCollision_signedRowPrice
    (Q : RegisteredPhysicalCollisionStage d i) (a : ℝ) : ℝ :=
  let price (A : MixedCollisionRow (d.windows.stage (scale i))) :=
    trialAnnularRowPrice (2*a/Q.softScale) (A.m+2-A.outputHard.card) (A.n+2-A.inputHard.card) A.price
  Q.taperBound^2 * (2 * ∑ k, price (Q.row k))

/-- The largest changed count on the physical rows, with the same
width for the reverse orientations. -/
def registeredPhysicalCollision_countWidth (Q : RegisteredPhysicalCollisionStage d i) : ℕ :=
  Finset.univ.sup fun k => (((Q.row k).m : ℤ)-(Q.row k).n).natAbs

/-- The selected collision read directly in its stage data. -/
theorem registeredPhysicalCollision_signedRows
    (Q : RegisteredPhysicalCollisionStage d i) (R : Data x d.windows a onset) :
    SignedCountRows x.F.number (Q.collision R) (registeredPhysicalCollision_countWidth Q : ℝ)
      (registeredPhysicalCollision_signedRowPrice Q a) := by
  apply movingOrderedWait_physicalCollision_signedRows x d R.profiles R.a_pos.le R.carrierStart i
    Q.measurableRegion Q.softBand Q.softScale_pos Finset.univ Q.row
    Q.taperMeasurable ((abs_nonneg _).trans (Q.taper_bound 0)) Q.taper_bound
  intro k hk
  have h := Finset.le_sup (f := fun k => (((Q.row k).m : ℤ)-(Q.row k).n).natAbs) hk
  have h' : (((Q.row k).m : ℤ)-(Q.row k).n).natAbs ≤ registeredPhysicalCollision_countWidth Q := h
  simpa only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast] using
    (Nat.cast_le.mpr h' : _ ≤ (registeredPhysicalCollision_countWidth Q : ℝ))

end QG.Scalar.Fields
