import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionLadders
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionMeasuredLimit

/-! The original exterior projection removes every discarded soft
occupation of the all-count mixed collision. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.CellRegion Canonical.RadialDelay
open private collisionCartesianInput_annular
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionCartesianSum
open private collisionTaper_borel from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSandwich

variable {c : Constants} {M : UpperMesh}
variable (x : Realized c) (d : Design c M) (F : Profiles) (a start : ℝ) (n : ℕ)
variable {V : Set Space3} (hV : MeasurableSet V)
variable (hSoft : V ⊆ movingOrderedWait_softBand (c.hbar/c.mass) (scale n))

/-- The literal Cartesian slice on both normalized physical columns,
before the cap used to prove boundedness of the full sum. -/
def movingOrderedWait_collisionUncappedSlice (o i b j l : ℕ)
    (T : CollisionCartesianRows V (c.hbar/c.mass) (scale n) o i b j l) (z : ℕ × ℕ) : Op x.H :=
  (trialDividedLadderFactor (scale n) o i z.1 : ℂ) •
    (movingOrderedWait_collisionCartesianInput x.F hV (c.hbar/c.mass) (scale n) hSoft (z.1+o) (l+b) z.2).adjoint.comp
      ((T z.1 z.2).comp
        (movingOrderedWait_collisionCartesianInput x.F hV (c.hbar/c.mass) (scale n) hSoft (z.1+i) (l+j) z.2))

/-- The ordinary energy floor bounds the active soft occupation on the
entered column, irrespective of the number of inactive soft spectators. -/
theorem movingOrderedWait_collisionCartesianSlice_exterior {L : ℝ} (hL : 0 < L)
    (hAnn : ∀ k ∈ V, L / scale n ≤ c.hbar / c.mass * ‖k‖) (o i b j l : ℕ)
    (T : CollisionCartesianRows V (c.hbar/c.mass) (scale n) o i b j l) (z : ℕ × ℕ) :
    (movingOrderedWait_collisionCartesianSlice x.F hV hSoft o i b j l (B := 2*a/L) T z).comp
        (movingOrderedWait_collisionProjection x d F a start n) =
      (movingOrderedWait_collisionUncappedSlice x n hV hSoft o i b j l T z).comp
        (movingOrderedWait_collisionProjection x d F a start n) := by
  by_cases hz : (z.1 : ℝ) ≤ (2*a/L)*(scale n)^2
  · simp only [movingOrderedWait_collisionCartesianSlice, ite_eq_left hz,
      movingOrderedWait_collisionUncappedSlice]
  let P := movingOrderedWait_collisionProjection x d F a start n
  let I := movingOrderedWait_collisionCartesianInput x.F hV (c.hbar/c.mass) (scale n) hSoft (z.1+i) (l+j) z.2
  have hp : (2*a/L)*(scale n)^2 < ((z.1+i : ℕ) : ℝ) :=
    (lt_of_not_ge hz).trans_le (by exact_mod_cast Nat.le_add_right z.1 i)
  have hP := movingOrderedWait_collision_annularProjection_zero x d F a start n hV hL hAnn hp ((l+j)+z.2)
  have hI (v : x.H.E) : I (P v) = 0 := by
    have h := collisionCartesianInput_annular x.F hV hSoft (z.1+i) (l+j) z.2 (P v)
    rw [← h]
    change I ((trialAnnularProjection x.F hV (z.1+i) ((l+j)+z.2)).comp P v) = 0
    rw [hP, zero_apply, map_zero]
  apply ContinuousLinearMap.ext
  intro v
  simp only [movingOrderedWait_collisionCartesianSlice, ite_eq_right hz, ContinuousLinearMap.comp_apply,
    zero_apply, movingOrderedWait_collisionUncappedSlice, smul_apply]
  change 0 = (trialDividedLadderFactor (scale n) o i z.1 : ℂ) •
    (movingOrderedWait_collisionCartesianInput x.F hV (c.hbar/c.mass) (scale n) hSoft (z.1+o) (l+b) z.2).adjoint
      (T z.1 z.2 (I (P v)))
  rw [hI, map_zero, map_zero, smul_zero]

/-- The physical tapered sum has the literal uncapped row expansion and
the uniform mixed price on the original two-sided exterior region. -/
theorem movingOrderedWait_collisionCartesianSeries {L C D : ℝ} (hL : 0 < L)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hAnn : ∀ k ∈ V, L / scale n ≤ c.hbar / c.mass * ‖k‖)
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hχC : ∀ e, |χ e| ≤ C)
    (o i b j l : ℕ) (T : CollisionCartesianRows V (c.hbar/c.mass) (scale n) o i b j l)
    (hT : ∀ s e, ‖T s e‖ ≤ D) :
    let hR : 1 ≤ scale n := by unfold scale; exact one_le_pow₀ (by norm_num)
    let hB : 0 ≤ 2*a/L := div_nonneg (mul_nonneg (by norm_num) ha) hL.le
    let U := movingOrderedWait_collisionCartesianSum x.F hV hSoft o i b j l hR hB hD T hT
    let A := movingOrderedWait_collisionSandwich x d F a start n χ U
    ‖A‖ ≤ C^2 * trialAnnularRowPrice (2*a/L) o i D ∧
      ∀ v, HasSum (fun z : ℕ × ℕ => movingOrderedWait_collisionSandwich x d F a start n χ
        (movingOrderedWait_collisionUncappedSlice x n hV hSoft o i b j l T z) v) (A v) := by
  intro hR hB U A
  refine ⟨(movingOrderedWait_collisionSandwich_norm x d F a start n hχ hC hχC U).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (movingOrderedWait_collisionCartesianSum_norm x.F hV hSoft o i b j l hR hB hD T hT) (sq_nonneg C)
  intro v
  let P := movingOrderedWait_collisionProjection x d F a start n
  let W := x.F.energy.bounded (fun k => (χ (k / scale n) : ℂ))
  have hComm : Commute P W := movingOrderedWait_collisionProjection_commutes x d F a start n
    (collisionTaper_borel n hχ hχC)
  have hs := (P*W).hasSum
    (movingOrderedWait_collisionCartesianSum_hasSum x.F hV hSoft o i b j l hR hB hD T hT ((W*P) v))
  refine hs.congr_fun fun z => ?_
  have he := DFunLike.congr_fun (movingOrderedWait_collisionCartesianSlice_exterior x d F a start n
    hV hSoft hL hAnn o i b j l T z) (W v)
  have he' : P (W v) = (W*P) v := DFunLike.congr_fun hComm.eq v
  change movingOrderedWait_collisionCartesianSlice x.F hV hSoft o i b j l (B := 2*a/L) T z (P (W v)) =
    movingOrderedWait_collisionUncappedSlice x n hV hSoft o i b j l T z (P (W v)) at he
  rw [he'] at he
  exact congrArg (P*W : Op x.H) he.symm

end QG.Scalar.Fields
