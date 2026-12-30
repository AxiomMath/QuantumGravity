import QG.Approximation.FiniteNets.MatrixRun

/-! Uniform propagation of a small error through finite contractions and sums. The same estimates cover the zero eigenvalue and times on the boundary. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator

structure Coupled {E : Type} [NormedAddCommGroup E] (δ R : ℝ) (x y : E) : Prop where
  left : ‖x‖ ≤ R
  right : ‖y‖ ≤ R
  error : ‖x - y‖ ≤ δ * R

namespace Coupled

variable {E : Type} [NormedAddCommGroup E] {δ R S : ℝ} {x y u w : E}

theorem nonneg (h : Coupled δ R x y) : 0 ≤ R := (norm_nonneg _).trans h.left

theorem mono (h : Coupled δ R x y) (hδ : 0 ≤ δ) (hR : R ≤ S) :
    Coupled δ S x y :=
  ⟨h.left.trans hR,h.right.trans hR,h.error.trans (mul_le_mul_of_nonneg_left hR hδ)⟩

theorem add (h : Coupled δ R x y) (h' : Coupled δ S u w) :
    Coupled δ (R+S) (x+u) (y+w) := by
  refine ⟨(norm_add_le ..).trans (add_le_add h.left h'.left),
    (norm_add_le ..).trans (add_le_add h.right h'.right),?_⟩
  rw [add_sub_add_comm,mul_add]
  exact (norm_add_le ..).trans (add_le_add h.error h'.error)

theorem sum {ι : Type} [Fintype ι] {x y : ι → E} {C : ι → ℝ}
    (h : ∀ i, Coupled δ (C i) (x i) (y i)) :
    Coupled δ (∑ i, C i) (∑ i, x i) (∑ i, y i) := by
  refine ⟨(norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => (h i).left),
    (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => (h i).right),?_⟩
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => (h i).error)

theorem same (hδ : 0 ≤ δ) (hx : ‖x‖ ≤ R) : Coupled δ R x x :=
  ⟨hx,hx,by rw [sub_self,norm_zero]; exact mul_nonneg hδ ((norm_nonneg _).trans hx)⟩

variable [InnerProductSpace ℂ E]

theorem inner (h : Coupled δ R x y) (h' : Coupled δ S u w) :
    Coupled δ (2 * R * S) ⟪x,u⟫_ℂ ⟪y,w⟫_ℂ := by
  have hr := h.nonneg
  have hs := h'.nonneg
  have hl : R*S ≤ 2*R*S := by nlinarith
  refine ⟨(norm_inner_le_norm ..).trans ((mul_le_mul h.left h'.left (norm_nonneg _) hr).trans hl),
    (norm_inner_le_norm ..).trans ((mul_le_mul h.right h'.right (norm_nonneg _) hr).trans hl),?_⟩
  rw [← sub_add_sub_cancel _ ⟪y,u⟫_ℂ _, ← inner_sub_left, ← inner_sub_right]
  refine (norm_add_le ..).trans ((add_le_add (norm_inner_le_norm ..)
    (norm_inner_le_norm ..)).trans ?_)
  exact (add_le_add (mul_le_mul h.error h'.left (norm_nonneg _) ((norm_nonneg _).trans h.error))
    (mul_le_mul h.right h'.error (norm_nonneg _) hr)).trans_eq (by ring)

theorem smul {a b : ℂ} (h : Coupled δ R a b) (h' : Coupled δ S u w) :
    Coupled δ (2 * R * S) (a • u) (b • w) := by
  have hr := h.nonneg
  have hs := h'.nonneg
  have hl : R*S ≤ 2*R*S := by nlinarith
  refine ⟨by rw [norm_smul]; exact (mul_le_mul h.left h'.left (norm_nonneg _) hr).trans hl,
    by rw [norm_smul]; exact (mul_le_mul h.right h'.right (norm_nonneg _) hr).trans hl,?_⟩
  rw [← sub_add_sub_cancel _ (b • u) _, ← sub_smul, ← smul_sub]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul]
  exact (add_le_add (mul_le_mul h.error h'.left (norm_nonneg _) ((norm_nonneg _).trans h.error))
    (mul_le_mul h.right h'.error (norm_nonneg _) hr)).trans_eq (by ring)

end Coupled
end QG.Approximation
