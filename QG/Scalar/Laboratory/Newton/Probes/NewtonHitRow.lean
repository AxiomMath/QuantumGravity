import QG.Scalar.Laboratory.Newton.Probes.NewtonHitShift

/-! Moving the selected occupation test across a single finite-count row. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The row on selected inputs is the selected part of the lifted row
plus the generator commutator on the enlarged count square. -/
theorem newton_hit_row {c : Constants} (D : NewtonLocalGroup c) {V : Set Space3}
    {k : ℕ} {R : Op completedHilbert} (hR : NewtonHitSelected V (k+1) R)
    (n : ℕ) :
    D.row n * (R * newtonHitQ n) =
      (R * newtonHitQ (n+1)) * (D.row n * newtonHitQ n) +
        newtonHitBracket D (n+1) R * newtonHitQ n := by
  let Q := newtonHitQ n
  let P := newtonHitQ (n+1)
  let K := newtonHitK D (n+1+1)
  have hPQ : P * Q = Q := (newtonHitQ_mul (Nat.le_succ n)).2
  have hCQ : R * Q = Q * R := (hR.count n).eq
  have hCP : R * P = P * R := (hR.count (n+1)).eq
  have hK : K * Q = D.row n * Q := newtonHitK_right D (by omega)
  have hRow : P * (K * Q) = K * Q := by
    rw [hK]
    exact (newton_hit_stone D R n).2.1
  have hLeft : P * (K * (R * Q)) = K * (R * Q) := by
    rw [hCQ, ← mul_assoc K Q R, ← mul_assoc P (K * Q) R, hRow]
  have hUseRow : K * (R * Q) = D.row n * (R * Q) := by
    rw [hCQ, ← mul_assoc, hK, mul_assoc, ← hCQ]
  have hBracket : newtonHitBracket D (n+1) R * Q =
      K * (R * Q) - (R * P) * (K * Q) := by
    rw [newtonHitBracket_eq D (Nat.lt_succ_self (n+1))]
    change (P * (K * R - R * K) * P) * Q = _
    rw [mul_assoc (P * (K * R - R * K)) P Q, hPQ, mul_sub, sub_mul]
    simp only [mul_assoc]
    rw [hLeft, ← mul_assoc P R (K * Q), ← hCP, mul_assoc R P (K * Q)]
  change D.row n * (R * Q) =
    (R * P) * (D.row n * Q) + newtonHitBracket D (n+1) R * Q
  rw [← hK, hBracket, hUseRow]
  abel

end QG.Scalar.Laboratory
