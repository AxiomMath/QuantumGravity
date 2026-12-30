import QG.Scalar.Scattering.LateTime.Waves.LateLowerPolynomial
import QG.Scalar.Scattering.LateTime.Waves.LateManyLinear
import QG.Scalar.Scattering.LateTime.Waves.LateManyProduct

/-! Quantitative many-group bounds for the two physical lower polynomials. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Canonical LogMass

variable {c : Constants} {x : Realized c}

private theorem lateMany_ordered {T : ℕ → Op x.H} {count : ℕ → ℕ} {m : ℕ}
    (h : ∀ i < m, LateManyAction x (count i) (count (i+1)) (T i)) :
    LateManyAction x (count 0) (count m) (orderedEndProduct id (fun i : Fin m => T i.val)) := by
  induction m with
  | zero => exact LateManyAction.one
  | succ m ih =>
      change LateManyAction x (count 0) (count (m+1))
        (T m * orderedEndProduct id (fun i : Fin m => T i.val))
      exact (h m (Nat.lt_succ_self m)).mul (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

private theorem lateMany_polynomial_of_steps (T : ℕ → Op x.H) (count : ℕ → ℕ) (k : ℕ)
    (hcount : Monotone count)
    (hT : ∀ i < k, LateManyAction x (count i) (count (i+1)) (T i)) :
    LateManyAction x (count 0) (count k) (latePolynomial x k T) := by
  unfold latePolynomial
  apply LateManyAction.sum
  intro j hj
  have hjk := Finset.mem_range.mp hj
  have hprod := lateMany_ordered (T := T) (count := count) (m := j)
    (fun i hi => hT i (hi.trans hjk))
  exact (hprod.count le_rfl (hcount hjk.le)).smul _

variable {p : Packets x} {A : CollisionData} {ϑ : Cutoff} {d : ActiveBands.Data}
    {B b : ℝ} {L : LowerClock.Data p A ϑ d B}

/-- The shift raises the count by at most one per letter. Each subsequent
compression acts within its chosen count cap. -/
theorem late_many_polynomial (hp : LowerClockPrescription L)
    (G : LowerClockGatedOperator p A ϑ d b) (N k : ℕ)
    (hS : ∀ n ≤ N+2*k, LateManyAction x n (n+1) (hardShiftGatedSkew L.shifts.small.1 hp.half))
    (hC : ∀ n ≤ N+2*k+k*(k+2), LateManyAction x n n (lateCompression G n)) :
    LateManyAction x N (N+2*k+k*(k+2)) (lateLowerPolynomial hp G N k) := by
  have hShift : LateManyAction x N (N+2*k)
      (latePolynomial x (2*k) (fun _ => hardShiftGatedSkew L.shifts.small.1 hp.half)) := by
    have h := lateMany_polynomial_of_steps (fun _ => hardShiftGatedSkew L.shifts.small.1 hp.half)
      (fun j => N+j) (2*k) (fun _ _ hj => Nat.add_le_add_left hj N) (fun j hj => by
        simpa only [Nat.add_assoc] using hS (N+j) (Nat.add_le_add_left hj.le N))
    simpa only [Nat.add_zero] using h
  let count (j : ℕ) := N+2*k+j*(k+2)
  have hcount : Monotone count :=
    fun _ _ hj => Nat.add_le_add_left (Nat.mul_le_mul_right (k+2) hj) (N+2*k)
  have hCompress : LateManyAction x (N+2*k) (count k)
      (latePolynomial x k (fun i => lateCompression G (count (i+1)))) := by
    have h := lateMany_polynomial_of_steps (fun i => lateCompression G (count (i+1))) count k hcount
      (fun j hj => (hC (count (j+1)) (hcount (Nat.succ_le_of_lt hj))).count
        (hcount (Nat.le_succ j)) le_rfl)
    simpa only [show count 0 = N+2*k by simp [count]] using h
  exact hCompress.mul hShift

end QG.Scalar.Scattering
