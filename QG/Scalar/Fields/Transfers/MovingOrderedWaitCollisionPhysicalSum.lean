import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSeparatedRow
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionExteriorSum

/-! The tapered physical collision for the original stage and annulus. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.CellRegion Canonical.RadialDelay

variable {c : Constants} {M : UpperMesh}
variable (x : Realized c) (d : Design c M) (F : Profiles) (a start : ℝ) (n : ℕ)
variable {V : Set Space3} (hV : MeasurableSet V)
variable (hSoft : V ⊆ movingOrderedWait_softBand (c.hbar/c.mass) (scale n))

private theorem collisionScale_ge_one (n : ℕ) : 1 ≤ scale n := by
  unfold scale
  exact one_le_pow₀ (by norm_num)

variable {L : ℝ} (hL : 0 < L) (ha : 0 ≤ a)

private theorem collisionSoftCap_nonneg (a : ℝ) {L : ℝ} (hL : 0 < L) (ha : 0 ≤ a) :
    0 ≤ 2*a/L := div_nonneg (mul_nonneg (by norm_num) ha) hL.le

/-- The same original exterior cut, real taper and dyadic stage index
on both directions of the collision. The soft count cap comes from
the lower annular energy, with no cap on the inactive soft list. -/
def movingOrderedWait_physicalPairedCollision {ι : Type*} (s : Finset ι)
    (rows : ι → MixedCollisionRow (d.windows.stage (scale n))) (χ : ℝ → ℝ) : Op x.H :=
  movingOrderedWait_collisionSandwich x d F a start n χ
    (movingOrderedWait_separatedCollisionPaired x.F hV hSoft (B := 2*a/L) (collisionScale_ge_one n)
      (collisionSoftCap_nonneg a hL ha) s rows)

set_option maxHeartbeats 700000 in
theorem movingOrderedWait_physicalPairedCollision_selfAdjoint {ι : Type*} (s : Finset ι)
    (rows : ι → MixedCollisionRow (d.windows.stage (scale n))) {χ : ℝ → ℝ} (hχ : Measurable χ)
    {C : ℝ} (hχC : ∀ e, |χ e| ≤ C) :
    IsSelfAdjoint (movingOrderedWait_physicalPairedCollision x d F a start n hV hSoft hL ha s rows χ) := by
  let U := movingOrderedWait_separatedCollisionPaired x.F hV hSoft (B := 2*a/L)
    (collisionScale_ge_one n) (collisionSoftCap_nonneg a hL ha) s rows
  change star (movingOrderedWait_collisionSandwich x d F a start n χ U) = _
  rw [movingOrderedWait_collisionSandwich_star x d F a start n hχ hχC U,
    show star U = U from (movingOrderedWait_separatedCollisionPaired_selfAdjoint x.F hV hSoft
      (collisionScale_ge_one n) (collisionSoftCap_nonneg a hL ha) s rows).star_eq]
  rfl

/-- Only the fixed active degrees, the compact measured row prices and
the two exterior tapers enter the bound on the physical finite list. -/
theorem movingOrderedWait_physicalPairedCollision_norm {ι : Type*} (s : Finset ι)
    (rows : ι → MixedCollisionRow (d.windows.stage (scale n))) {χ : ℝ → ℝ} (hχ : Measurable χ)
    {C : ℝ} (hC : 0 ≤ C) (hχC : ∀ e, |χ e| ≤ C) :
    ‖movingOrderedWait_physicalPairedCollision x d F a start n hV hSoft hL ha s rows χ‖ ≤
      C^2 * (2 * ∑ e ∈ s, trialAnnularRowPrice (2*a/L) ((rows e).m+2-(rows e).outputHard.card)
        ((rows e).n+2-(rows e).inputHard.card) (rows e).price) := by
  let A := movingOrderedWait_separatedCollisionSum x.F hV hSoft (B := 2*a/L)
    (collisionScale_ge_one n) (collisionSoftCap_nonneg a hL ha) s rows
  let R := movingOrderedWait_separatedCollisionSum x.F hV hSoft (B := 2*a/L)
    (collisionScale_ge_one n) (collisionSoftCap_nonneg a hL ha) s (fun e => (rows e).reverse)
  have hA : A.adjoint = R := movingOrderedWait_separatedCollisionSum_adjoint x.F hV hSoft
    (collisionScale_ge_one n) (collisionSoftCap_nonneg a hL ha) s rows
  have hAR : ‖R‖ = ‖A‖ := hA ▸ ContinuousLinearMap.adjoint.norm_map A
  have hbound := movingOrderedWait_separatedCollisionSum_norm x.F hV hSoft
    (collisionScale_ge_one n) (collisionSoftCap_nonneg a hL ha) s rows
  change ‖movingOrderedWait_collisionSandwich x d F a start n χ (A+R)‖ ≤ _
  refine (movingOrderedWait_collisionSandwich_norm x d F a start n hχ hC hχC (A+R)).trans ?_
  apply mul_le_mul_of_nonneg_left ((norm_add_le A R).trans ?_) (sq_nonneg C)
  rw [hAR, ← two_mul]
  exact mul_le_mul_of_nonneg_left hbound (by norm_num)

private def physicalSeparatedRows {j : ℕ} (A : MixedCollisionRow j) :
    CollisionCartesianRows V (c.hbar/c.mass) (scale n) (A.m+2-A.outputHard.card)
      (A.n+2-A.inputHard.card) A.outputHard.card A.inputHard.card A.l :=
  fun s e => movingOrderedWait_collisionInactiveLift
    (movingOrderedWait_collisionAnnularLift hV
      (movingOrderedWait_collisionActiveCompress hV (c.hbar/c.mass) (scale n)
        (A.separatedOrdered c (scale n))) s) e

/-- For each concrete measured coefficient, the entered tapered operator
is the uncapped sum with the original divided-ladder coefficient. -/
theorem MixedCollisionRow.separatedCountRow_exterior_hasSum
    (A : MixedCollisionRow (d.windows.stage (scale n)))
    (hAnn : ∀ k ∈ V, L / scale n ≤ c.hbar / c.mass * ‖k‖)
    {χ : ℝ → ℝ} (hχ : Measurable χ) {C : ℝ} (hC : 0 ≤ C) (hχC : ∀ e, |χ e| ≤ C) (v : x.H.E) :
    HasSum (fun z : ℕ × ℕ => movingOrderedWait_collisionSandwich x d F a start n χ
      (movingOrderedWait_collisionUncappedSlice x n hV hSoft (A.m+2-A.outputHard.card)
        (A.n+2-A.inputHard.card) A.outputHard.card A.inputHard.card A.l
        (physicalSeparatedRows (c := c) n hV A) z) v)
      (movingOrderedWait_collisionSandwich x d F a start n χ
        (A.separatedCountRow x.F hV hSoft (B := 2*a/L) (collisionScale_ge_one n)
          (collisionSoftCap_nonneg a hL ha)) v) := by
  let K := movingOrderedWait_collisionActiveCompress hV (c.hbar/c.mass) (scale n)
    (A.separatedOrdered c (scale n))
  have hRows (s e : ℕ) : ‖physicalSeparatedRows (c := c) n hV A s e‖ ≤ ‖K‖ :=
    (movingOrderedWait_collisionInactiveLift_norm _ e).trans (movingOrderedWait_collisionAnnularLift_norm hV K s)
  exact (movingOrderedWait_collisionCartesianSeries x d F a start n hV hSoft hL ha hC
    (norm_nonneg K) hAnn hχ hχC (A.m+2-A.outputHard.card) (A.n+2-A.inputHard.card)
    A.outputHard.card A.inputHard.card A.l (physicalSeparatedRows (c := c) n hV A) hRows).2 v

end QG.Scalar.Fields
