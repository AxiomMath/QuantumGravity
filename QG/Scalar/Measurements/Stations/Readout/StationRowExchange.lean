import QG.Scalar.Measurements.Stations.Readout.StationRowSolve

noncomputable section

open QG.Canonical.StationFlags
open scoped Classical Matrix

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {α β γ : Type} [Fintype α] [Fintype β]

/-- The coordinate projection onto the port axes exchanged at step `n`. -/
def stationRowBlock (r : β → ℕ) (n : ℕ) : Matrix β β ℝ :=
  Matrix.diagonal fun i => if r i = n then 1 else 0

/-- The chronological exchange recurrence yields the strict triangular system and all prefix fields. -/
theorem stationRowExchange (G : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (r : AxisIndex β → ℕ) (x : ℕ → Matrix (AxisIndex α) γ ℝ)
    (z : Matrix (AxisIndex β) γ ℝ)
    (h : ∀ n, x (n + 1) = x n + G * stationRowBlock r n * (z - symplecticAdjoint G * x n)) :
    let y := Matrix.of fun i j => (symplecticAdjoint G * x (r i)) i j
    let D := stationRowLower r (symplecticAdjoint G * G - 1)
    (1 + D) * y = symplecticAdjoint G * x 0 + D * z ∧
    (∀ n, x n = x 0 + G * Matrix.diagonal (fun i => if r i < n then (1:ℝ) else 0) * (z - y)) ∧
    (∀ N, (∀ i, r i < N) → x N = x 0 + G * (z - y)) ∧
    (IsUnit (1 + D) → y = (1 + D)⁻¹ * (symplecticAdjoint G * x 0 + D * z)) := by
  intro y D
  let S := symplecticAdjoint G
  let P (n : ℕ) : Matrix (AxisIndex β) (AxisIndex β) ℝ :=
    Matrix.diagonal fun i => if r i < n then 1 else 0
  have hBlock (n : ℕ) : stationRowBlock r n * (z - S * x n) =
      stationRowBlock r n * (z - y) := by
    ext i j
    simp only [stationRowBlock, Matrix.diagonal_mul, Matrix.sub_apply]
    by_cases hi : r i = n
    · simp [hi, y, S]
    · simp [hi]
  have hSplit (n : ℕ) : P (n + 1) = P n + stationRowBlock r n := by
    ext i j
    simp only [P, stationRowBlock, Matrix.add_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · simp only [ite_eq_left hij]
      rcases lt_trichotomy (r i) n with hlt | heq | hgt
      · simp [hlt, hlt.ne, hlt.trans n.lt_succ_self]
      · simp [heq]
      · have hnot : ¬ r i < n + 1 := by omega
        simp [hnot, hgt.ne', hgt.not_gt]
    · simp [hij]
  have hPrefix (n : ℕ) : x n = x 0 + G * P n * (z - y) := by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      calc
        _ = x n + G * (stationRowBlock r n * (z - S * x n)) := by rw [h, Matrix.mul_assoc]
        _ = _ := by
          rw [hBlock, ← Matrix.mul_assoc, ih, hSplit, Matrix.mul_add, Matrix.add_mul, add_assoc]
  have hLower : D = stationRowLower r (S * G) := by
    ext i j
    by_cases hlt : r j < r i
    · have hne : i ≠ j := fun hij => hlt.ne (congrArg r hij.symm)
      simp [D, S, stationRowLower, hlt, Matrix.one_apply_ne hne]
    · simp [D, stationRowLower, hlt]
  have hEntry (i k : AxisIndex β) : (S * G * P (r i)) i k = D i k := by
    rw [hLower, show P (r i) = Matrix.diagonal (fun j => if r j < r i then (1:ℝ) else 0) from rfl,
      Matrix.mul_diagonal]
    by_cases hlt : r k < r i <;> simp [stationRowLower, hlt]
  have hSlot : y = S * x 0 + D * (z - y) := by
    ext i j
    change (S * x (r i)) i j = (S * x 0 + D * (z - y)) i j
    rw [hPrefix (r i), Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.add_apply, Matrix.add_apply]
    congr 1
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hEntry]
  have hTri : (1 + D) * y = S * x 0 + D * z := by
    rw [Matrix.add_mul, Matrix.one_mul]
    calc
      _ = (S * x 0 + D * (z - y)) + D * y := congrArg (· + D * y) hSlot
      _ = _ := by rw [Matrix.mul_sub]; abel
  refine ⟨hTri, hPrefix, ?_, ?_⟩
  · intro N hN
    rw [hPrefix N]
    have hFull : P N = 1 := by simp only [P, hN, ite_true, Matrix.diagonal_one]
    rw [hFull, Matrix.mul_one]
  · intro hUnit
    have hInv : (1 + D)⁻¹ * (1 + D) = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
    calc
      _ = (1 + D)⁻¹ * ((1 + D) * y) := by rw [← Matrix.mul_assoc, hInv, Matrix.one_mul]
      _ = _ := by rw [hTri]

end QG.Scalar.Measurements.Stations
