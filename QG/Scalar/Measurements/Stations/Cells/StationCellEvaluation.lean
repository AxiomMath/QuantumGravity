import QG.Scalar.Measurements.Stations.Cells.StationCellWave

/-! Evaluation of the scaled cell recurrence at a real angular eigenvalue. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval

namespace QG.Scalar.Measurements.Stations.StationCellWave

set_option autoImplicit false

variable (W : StationCellWave) (f : ℝ → ℝ) (a : ℝ)

/-- Evaluate the angular polynomial of the transverse jet. -/
def evalJet (j : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range (j + 1), a ^ k * W.jet f j k x

/-- The scaled wave load with each affine potential evaluated at the angular eigenvalue. -/
def evalLoad (j : ℕ) (x : ℝ) :=
  W.jac x * ∑ i : Fin (j + 1), (j.choose i.val : ℝ) * W.width ^ (j + 2 - i.val) *
    ((W.potential (j - i.val) false x + a * W.potential (j - i.val) true x) *
      W.evalJet f a i.val x)

theorem evalJet_zero : W.evalJet f a 0 = f := by
  funext x
  simp [evalJet, W.jet_zero]

/-- The evaluated wave load is the polynomial with the load coefficients. -/
theorem evalLoad_eq (j : ℕ) (x : ℝ) :
    W.evalLoad f a j x = ∑ k ∈ Finset.range (j + 2), a ^ k * W.load f j k x := by
  let c (i : Fin (j + 1)) := (j.choose i.val : ℝ) * W.width ^ (j + 2 - i.val)
  let P (i : Fin (j + 1)) (k : ℕ) :=
    stationCellProduct (W.potential (j - i.val) false x) (W.potential (j - i.val) true x)
      (fun l => W.jet f i.val l x) k
  have hP (i : Fin (j + 1)) :
      (∑ k ∈ Finset.range (j + 2), a ^ k * P i k) =
        (W.potential (j - i.val) false x + a * W.potential (j - i.val) true x) *
          W.evalJet f a i.val x :=
    stationCellProduct_eval _ _ a _ (Nat.le_of_lt_succ i.isLt) fun k hk => by
      rw [W.jet_zero_of_lt f hk, Pi.zero_apply]
  calc
    W.evalLoad f a j x = W.jac x * (∑ i, c i * (∑ k ∈ Finset.range (j + 2), a ^ k * P i k)) := by
      simp only [hP]
      rfl
    _ = W.jac x * (∑ i, ∑ k ∈ Finset.range (j + 2), a ^ k * (c i * P i k)) := by
      simp only [Finset.mul_sum, mul_left_comm (c _) (a ^ _)]
    _ = W.jac x * (∑ k ∈ Finset.range (j + 2), ∑ i, a ^ k * (c i * P i k)) := by
      rw [Finset.sum_comm]
    _ = _ := by
      change W.jac x * (∑ k ∈ Finset.range (j + 2), ∑ i, a ^ k * (c i * P i k)) =
        ∑ k ∈ Finset.range (j + 2), a ^ k * (W.jac x * ∑ i, c i * P i k)
      simp only [Finset.mul_sum, mul_left_comm (a ^ _) (W.jac x)]

private theorem integral_evalLoad (j : ℕ) {x : ℝ} (hx : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hC : ∀ k, ContinuousOn (W.load f j k) (Icc (-(1 / 2 : ℝ)) (1 / 2))) :
    (∫ y in (-(1 / 2 : ℝ))..x, W.evalLoad f a j y) =
      ∑ k ∈ Finset.range (j + 2), a ^ k * ∫ y in (-(1 / 2 : ℝ))..x, W.load f j k y := by
  have hBounds : uIcc (-(1 / 2 : ℝ)) x ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
    uIcc_subset_Icc (left_mem_Icc.mpr (by norm_num)) hx
  simp_rw [W.evalLoad_eq f a j]
  rw [intervalIntegral.integral_finsetSum (f := fun k y => a ^ k * W.load f j k y) (fun k _ =>
    (continuousOn_const.mul ((hC k).mono hBounds)).intervalIntegrable)]
  simp only [intervalIntegral.integral_const_mul]

/-- The coefficient recurrence evaluates to the scaled wave recurrence. -/
theorem evalJet_succ (j : ℕ) {x : ℝ} (hx : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hD : ∀ k, DifferentiableAt ℝ (W.jet f j k) x)
    (hC : ∀ k, ContinuousOn (W.load f j k) (Icc (-(1 / 2 : ℝ)) (1 / 2))) :
    W.evalJet f a (j + 1) x = (-(1 / 2 : ℝ)) * W.rate x * deriv (W.evalJet f a j) x +
      (1 / 2 : ℝ) * ∫ y in (-(1 / 2 : ℝ))..x, W.evalLoad f a j y := by
  have hDeriv : (∑ k ∈ Finset.range (j + 2), a ^ k * deriv (W.jet f j k) x) =
      deriv (W.evalJet f a j) x :=
    stationCellDerivative_eval a (W.jet f j) j x hD (W.jet_zero_of_lt f (Nat.lt_succ_self j))
  let c := (-(1 / 2 : ℝ)) * W.rate x
  calc
    W.evalJet f a (j + 1) x =
        ∑ k ∈ Finset.range (j + 2), a ^ k *
          (c * deriv (W.jet f j k) x + (1 / 2 : ℝ) *
            ∫ y in (-(1 / 2 : ℝ))..x, W.load f j k y) := by
      simp only [evalJet, W.jet_succ f j, c]
    _ = c * (∑ k ∈ Finset.range (j + 2), a ^ k * deriv (W.jet f j k) x) +
        (1 / 2 : ℝ) * (∑ k ∈ Finset.range (j + 2), a ^ k *
          ∫ y in (-(1 / 2 : ℝ))..x, W.load f j k y) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [hDeriv, ← W.integral_evalLoad f a j hx hC]

/-- Vanishing of all load moments forces the evaluated load integral to vanish. -/
theorem evalLoad_zero (j : ℕ)
    (hC : ∀ k, ContinuousOn (W.load f j k) (Icc (-(1 / 2 : ℝ)) (1 / 2)))
    (hM : ∀ k, k < j + 2 → W.moment f j k = 0) :
    (∫ y in (-(1 / 2 : ℝ))..(1 / 2), W.evalLoad f a j y) = 0 := by
  rw [W.integral_evalLoad f a j (right_mem_Icc.mpr (by norm_num)) hC]
  apply Finset.sum_eq_zero
  intro k hk
  change a ^ k * W.moment f j k = 0
  rw [hM k (Finset.mem_range.mp hk), mul_zero]


end QG.Scalar.Measurements.Stations.StationCellWave
