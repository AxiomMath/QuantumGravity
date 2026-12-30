import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFrame

/-! The selected occupation tail and its compressed generator commutator
vanish on sufficiently low total output. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson

open private hit_adj_mul from QG.Scalar.Laboratory.Newton.Probes.NewtonHitAdjoint

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- One generator commutator is still approximable on the total square
and can lower the first possible output count by at most one. -/
theorem newton_hit_shift {c : Constants} {D : NewtonLocalGroup c} {V : Set Space3}
    (h : NewtonHitContractions D V) {k : ℕ} {R : Op completedHilbert}
    (hR : NewtonHitSelected V (k+1) R) {n : ℕ} (hn : k+1 ≤ n) :
    newtonHitBracket D n R ∈ newtonHitSpace V n ∧
      newtonHitQ k * newtonHitBracket D n R = 0 := by
  constructor
  · rw [← newtonHitBracket_square D n R]
    apply h.bracket
    obtain ⟨_, e, he, ho, hs, rfl⟩ := hR
    exact newton_hit_detector e he ho hs (k+1) (n+1)
  · have hKill : R * newtonHitQ (k+1) = 0 := (hR.count (k+1)).eq.trans hR.low
    have hLow : newtonHitQ k * R = 0 := by
      rw [← (hR.count k).eq, ← (newtonHitQ_mul (Nat.le_succ k)).2,
        ← mul_assoc, hKill, zero_mul]
    let K := newtonHitK D (n+1)
    have hRaise : newtonHitQ (k+1) * (D.row k * newtonHitQ k) = D.row k * newtonHitQ k := by
      ext v
      exact D.raises k (newtonHitQ k v) (newtonHitQ_count c k v)
    have hRight : R * (K * newtonHitQ k) = 0 := by
      rw [show K * newtonHitQ k = D.row k * newtonHitQ k from newtonHitK_right D
          ((Nat.le_of_succ_le hn).trans_lt (Nat.lt_succ_self n)),
        ← hRaise, ← mul_assoc, hKill, zero_mul]
    have hLeft : (newtonHitQ k * K) * R = 0 := by
      have hAdj : K.adjoint = K := newtonHitK_adj D (n+1)
      simpa only [hit_adj_mul, hR.project.isSelfAdjoint.adjoint_eq, hAdj, newtonHitQ_adj,
        map_zero] using congrArg ContinuousLinearMap.adjoint hRight
    rw [newtonHitBracket_eq D (Nat.lt_succ_self n)]
    change newtonHitQ k * (newtonHitQ n * (K * R - R * K) * newtonHitQ n) = 0
    rw [← mul_assoc, ← mul_assoc, (newtonHitQ_mul (Nat.le_of_succ_le hn)).1,
      mul_sub, ← mul_assoc (newtonHitQ k) K R, hLeft,
      ← mul_assoc (newtonHitQ k) R K, hLow, zero_mul, sub_zero, zero_mul]

end QG.Scalar.Laboratory
