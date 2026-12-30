import QG.Scalar.Integration.SlowRows.RegisteredSlowMixedRight

/-! The mixed part of `sp:I:obs:degrees` on the physical carrier. It has the original cut
and the whole adjoint. A total count prefix is used for readback only. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Fields.OccupiedSandwich Scattering
open Scattering.RadialRegistration (base)
open private slowRaiseCap from QG.Scalar.Integration.SlowRows.RegisteredSlowRaise
open private slow_mixed_tower slow_mixed_raise_cap from QG.Scalar.Integration.SlowRows.RegisteredSlowMixedTower

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem slow_adjoint_compression {H : Hilbert} {P Q R U : Op H}
    (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q)
    (h : P * U * P = Q * R * Q) :
    P * (U + U.adjoint) * P = Q * (R + R.adjoint) * Q := by
  have h' : P * star U * P = Q * star R * Q := by
    simpa only [star_mul, hP.star_eq, hQ.star_eq, mul_assoc] using congrArg star h
  rw [mul_add, add_mul, mul_add, add_mul, h]
  exact congrArg (Q * R * Q + ·) h'

/-- Every upward transition with both counts under the annular cap,
followed by the whole reverse row. The bound is uniform in the
shear cut, width of the enlarged annulus and number of spectators. -/
theorem slow_mixed_kernel (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (cut : ShearCut) {lo hi : ℝ},
      lo ≤ c.hbar / (2 * c.mass) → 2 * c.hbar / c.mass ≤ hi →
      ∀ {k : ℕ}, 2 ≤ r k →
      let P : ℕ → Op completedHilbert := fun n => (base c).F.number.P (Iic (n : ℝ))
      let Q := (slowAnnularCount c lo hi k).P (Iic (slowRaiseCap k))
      let R : ℕ → Op completedHilbert := canonicalCubicMixedRow (base c).F c cut k
      ∃ K : Op completedHilbert, SlowKernel c lo hi C 1 k K ∧
        (∀ n, P n * K * P n = Q * R n * Q) ∧
        ∀ n, K * P n = Q * R (n+1) * Q * P n := by
  obtain ⟨A, hA, hSplitter⟩ := slow_mixed_splitter c
  let B := (Fintype.card (Spins 3) : ℝ) * A
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) hA
  refine ⟨2 * B, by positivity, ?_⟩
  intro cut lo hi hlo hhi k hr P Q R
  choose T hT hNorm hRead using slow_mixed_tower c cut hlo hhi hr hA
    (fun m a => hSplitter cut k m a hr)
  let U := slowRaise k 1 T
  let K := U + U.adjoint
  have hSelf : IsSelfAdjoint K := by
    change star (U + star U) = U + star U
    rw [star_add, star_star, add_comm]
  have hCap (n : ℕ) : P n * U * P n =
      Q * (cubicMixedRaise (base c).F c cut k n : Op completedHilbert) * Q := by
    rw [← slow_mixed_raise_cap c cut hlo hhi hr n]
    simp only [U, slowRaise, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => hRead i n
  have hComp (n : ℕ) : P n * K * P n = Q * R n * Q :=
    slow_adjoint_compression ((base c).F.number.symm _ measurableSet_Iic)
      ((slowAnnularCount c lo hi k).symm _ measurableSet_Iic) (hCap n)
  have hRight := slow_mixed_right c cut lo hi k K hComp
  obtain ⟨motion, split⟩ := slow_mixed_laws c cut lo hi k K hRight
  exact ⟨K, ⟨slow_raise_price k 1 1 _ T hB (by decide) hT hNorm, hSelf, motion, split⟩,
    hComp, hRight⟩

end QG.Scalar.Integration.RegisteredSplitting
