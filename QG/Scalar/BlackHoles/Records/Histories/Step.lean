import QG.Scalar.BlackHoles.Records.Histories.VacuumColumn
import QG.Scalar.BlackHoles.Records.Histories.MixerMoment

/-! The individual transition used by the canonical path amplitude. -/

noncomputable section
open scoped Classical ComplexConjugate
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

def stepVector (u : t.Port) (z : Draw t) (s k : ℕ) (v : ℕ → ℂ) (b : ℕ) : ℂ :=
  ∑ a ∈ Finset.range (D d R s),
    (if ha : a < D d R s then
      if hb : b < D d R s then
        Driven.phase t u z k * contact t u s b 0 k * mixer t u z s ⟨b,hb⟩ ⟨a,ha⟩
      else 0
    else 0) * v a

def levelPair (d : Mesh) (R : ℝ) (s : ℕ) (v w : ℕ → ℂ) : ℂ :=
  ∑ b ∈ Finset.range (D d R s), v b * conj (w b)

theorem stepVector_fin (u : t.Port) (z : Draw t) (s k : ℕ) (v : ℕ → ℂ) (b : Fin (D d R s)) :
    stepVector t u z s k v b.val = Driven.phase t u z k * contact t u s b.val 0 k *
      ∑ a : Fin (D d R s), mixer t u z s b a * v a.val := by
  rw [stepVector, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dite_eq_left a.isLt, dite_eq_left b.isLt, mul_assoc]

theorem stepVector_support (u : t.Port) (z : Draw t) {s : ℕ} (hs : s ≤ s₀)
    (k : ℕ) (v : ℕ → ℂ) (b : ℕ) (hb : D d R (s-k*t.freq u) ≤ b) :
    stepVector t u z s k v b = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  by_cases h : b < D d R s
  · have hz : contact t u s b 0 k = 0 := by
      by_contra hn
      exact (vacuumColumn_support t u hs h hn).2.not_ge hb
    simp [h,hz]
  · simp [h]

theorem stepVector_pair (hR : 0 < R) (u : t.Port) (z : Draw t) {s : ℕ} (hs : s ≤ s₀)
    (k : ℕ) (v w : ℕ → ℂ) :
    levelPair d R (s-k*t.freq u) (stepVector t u z s k v) (stepVector t u z s k w) =
      ∑ b : Fin (D d R s), (‖contact t u s b.val 0 k‖^2 : ℝ) *
        (∑ a : Fin (D d R s), mixer t u z s b a * v a.val) *
        conj (∑ a : Fin (D d R s), mixer t u z s b a * w a.val) := by
  have hp : Driven.phase t u z k * conj (Driven.phase t u z k) = 1 := by
    unfold Driven.phase cis
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  unfold levelPair
  have hsub := Finset.range_subset_range.mpr (dimension_mono d hR (Nat.sub_le s (k*t.freq u)))
  rw [Finset.sum_subset hsub (fun i _ hi => by
    rw [stepVector_support t u z hs k v i (not_lt.mp (mt Finset.mem_range.mpr hi)),zero_mul]),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [stepVector_fin,stepVector_fin,map_mul,map_mul,Complex.sq_norm,← Complex.mul_conj]
  linear_combination (contact t u s b.val 0 k * conj (contact t u s b.val 0 k) *
    (∑ a : Fin (D d R s), mixer t u z s b a * v a.val) *
    conj (∑ a : Fin (D d R s), mixer t u z s b a * w a.val)) * hp

end QG.Scalar.Records
