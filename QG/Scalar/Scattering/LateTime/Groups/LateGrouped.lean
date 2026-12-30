import QG.Scalar.Scattering.LateTime.Waves.LateTreeProfile

/-! Label each current leg by its original incident slot. A split
duplicates one label. A contraction preserves the group momenta
precisely when the two labels agree. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel

variable {n m : ℕ}

/-- Total unscaled spatial momentum in one group. -/
def lateGrouped (ρ : Fin m → Fin n) (k : Shell m) (a : Fin n) : Space3 :=
  ∑ i, if ρ i = a then k i else 0

/-- Spatial flight on the original labels, in wave-number coordinates. -/
def lateGroupPhase (ρ : Fin m → Fin n) (t : ℝ) (k : Shell m) : ℂ :=
  cis (-t * ∑ a, ‖lateGrouped ρ k a‖)

/-- A dated term, with time-independent coefficient. -/
def lateGroupMode (ρ : Fin m → Fin n) (u : Sector m) (t : ℝ) : Sector m :=
  fun k i => lateGroupPhase ρ t k * u k i

/-- The incident annulus remains fixed through all unjoined paths. -/
def LateGroupBand (ρ : Fin m → Fin n) (u : Sector m) (a b : ℝ) : Prop :=
  ∀ k i, u k i ≠ 0 → ∀ j, ‖lateGrouped ρ k j‖ ∈ Icc a b

theorem lateGrouped_cons (i : Fin n) (ρ : Fin m → Fin n) (p : Space3) (k : Shell m)
    (a : Fin n) :
    lateGrouped (Fin.cons i ρ) (Fin.cons p k) a =
      (if i = a then p else 0) + lateGrouped ρ k a := by
  simp only [lateGrouped, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem lateGrouped_split (ρ : Fin (m+1) → Fin n) (k : Shell (m+2)) :
    lateGrouped (Fin.cons (ρ 0) ρ) k = lateGrouped ρ (fastTreeIncident k) := by
  funext a
  conv_lhs => arg 2; rw [← Fin.cons_self_tail k]
  rw [lateGrouped_cons]
  conv_lhs =>
    rhs
    rw [← Fin.cons_self_tail ρ, ← Fin.cons_self_tail (Fin.tail k)]
  conv_rhs => arg 1; rw [← Fin.cons_self_tail ρ]
  rw [fastTreeIncident,lateGrouped_cons,lateGrouped_cons]
  change (if ρ 0 = a then k 0 else 0) + ((if ρ 0 = a then k 1 else 0) + _) = _
  split <;> abel

theorem lateGrouped_join (ρ : Fin (m+2) → Fin n) (h : ρ 0 = ρ 1)
    (k : Shell (m+1)) (p : Space3) :
    lateGrouped ρ (fastTreeDaughters k p) = lateGrouped (Fin.tail ρ) k := by
  have he : ρ = Fin.cons (Fin.tail ρ 0) (Fin.tail ρ) := by
    have : ρ 0 = Fin.tail ρ 0 := h
    rw [← this, Fin.cons_self_tail]
  calc
    _ = lateGrouped (Fin.cons (Fin.tail ρ 0) (Fin.tail ρ)) (fastTreeDaughters k p) := by
      exact congrArg (fun r => lateGrouped r (fastTreeDaughters k p)) he
    _ = _ := by
      rw [lateGrouped_split]
      simp only [fastTreeIncident,fastTreeDaughters,← Fin.succ_zero_eq_one,Fin.cons_zero,
        Fin.cons_succ, Fin.tail_cons,add_sub_cancel,Fin.cons_self_tail]

theorem lateGrouped_perm (ρ : Fin m → Fin n) (σ : Equiv.Perm (Fin m)) (k : Shell m) :
    lateGrouped (ρ ∘ σ.symm) k = lateGrouped ρ (k ∘ σ) := by
  funext a
  unfold lateGrouped
  rw [← Equiv.sum_comp σ]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

theorem LateGroupBand.onto {ρ : Fin m → Fin n} {u : Sector m} {a b : ℝ}
    (hu : LateGroupBand ρ u a b) (ha : 0 < a) {k : Shell m} {i : Spins m}
    (hne : u k i ≠ 0) : Function.Surjective ρ := by
  intro j
  by_contra! hm
  have hz : lateGrouped ρ k j = 0 := by simp [lateGrouped,hm]
  have h := (hu k i hne j).1
  rw [hz,norm_zero] at h
  exact ha.not_ge h

theorem lateGroupPhase_norm (ρ : Fin m → Fin n) (t : ℝ) (k : Shell m) :
    ‖lateGroupPhase ρ t k‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

end QG.Scalar.Scattering
