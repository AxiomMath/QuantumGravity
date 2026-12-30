import QG.Approximation.Symbols.Horizontal

/-! Use exponentially separated horizontal radii. The large vertical vector and the closing vector can have comparable radii. Their dot products with the same horizontal pivot distinguish them. -/

noncomputable section
open Set Finset
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel

structure Polygon (n : ℕ) (B : ℝ) where
  positive : 0 < B
  upper : Fin n
  lower : Fin n
  pivot : Fin n
  distinct : upper ≠ lower
  first : pivot ≠ upper
  second : pivot ≠ lower
  slope : Fin n → ℝ
  range : ∀ i, slope i ∈ Ioo (0:ℝ) 1

namespace Polygon
variable {n : ℕ} {B : ℝ} (P : Polygon n B) {i : Fin n}

def small (i : Fin n) := i ≠ P.upper ∧ i ≠ P.lower

theorem pivot_small : P.small P.pivot := ⟨P.first,P.second⟩

theorem large (h : ¬P.small i) : i = P.upper ∨ i = P.lower := by
  unfold small at h
  tauto

instance (i : Fin n) : Decidable (P.small i) := by unfold small; infer_instance

def radius (B : ℝ) (j : ℕ) := (1+B)^j

theorem radius_pos (hB : 0 < B) (j : ℕ) : 0 < radius B j := by
  unfold radius
  positivity

theorem radius_sep (hB : 0 < B) {i j : ℕ} (h : i < j) :
    B * radius B i < radius B j := by
  calc
    _ < (1+B) * radius B i := mul_lt_mul_of_pos_right (by linarith) (radius_pos hB i)
    _ = radius B (i+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ 1+B) h

def side (i : Fin n) : Space3 :=
  if P.small i then radius B i • horizontal (P.slope i) else 0

def vertical (n : ℕ) (B : ℝ) := radius B n • axis 2

def balance : Space3 := -((∑ i, P.side i) + vertical n B)

def points (i : Fin n) :=
  P.side i + (if i = P.upper then vertical n B else 0) + (if i = P.lower then P.balance else 0)

theorem sum_zero : ∑ i, P.points i = 0 := by
  simp [points,sum_add_distrib,balance]

theorem points_upper : P.points P.upper = vertical n B := by
  simp [points,side,small,P.distinct]

theorem points_lower : P.points P.lower = P.balance := by
  simp [points,side,small,P.distinct.symm]

theorem points_small (h : P.small i) :
    P.points i = radius B i • horizontal (P.slope i) := by
  simp [points,side,h,h.1,h.2]

theorem norm_small (h : P.small i) : ‖P.points i‖ = radius B i := by
  rw [P.points_small h,norm_smul,Real.norm_of_nonneg (radius_pos P.positive _).le,
    horizontal_unit (P.range i),mul_one]

theorem height_upper : ⟪P.points P.upper,axis 2⟫_ℝ = radius B n := by
  rw [P.points_upper,vertical,real_inner_smul_left,real_inner_self_eq_norm_sq]
  simp [axis]

theorem height_lower : ⟪P.points P.lower,axis 2⟫_ℝ = -radius B n := by
  have h (i : Fin n) : ⟪P.side i,axis 2⟫_ℝ = 0 := by
    rw [side]
    split <;> simp [real_inner_smul_left,horizontal_plane]
  rw [P.points_lower,balance,inner_neg_left,inner_add_left,sum_inner,← P.points_upper,
    P.height_upper]
  simp [h]

theorem norm_large (h : ¬P.small i) : radius B n ≤ ‖P.points i‖ := by
  have he : |⟪P.points i,axis 2⟫_ℝ| = radius B n := by
    rcases P.large h with rfl|rfl
    · rw [P.height_upper,abs_of_pos (radius_pos P.positive _)]
    rw [P.height_lower,abs_neg,abs_of_pos (radius_pos P.positive _)]
  rw [← he]
  exact (abs_real_inner_le_norm _ _).trans_eq (by simp [axis])

theorem nonzero (i : Fin n) : P.points i ≠ 0 := by
  apply norm_pos_iff.mp
  by_cases hi : P.small i
  · rw [P.norm_small hi]
    exact radius_pos P.positive _
  exact (radius_pos P.positive _).trans_le (P.norm_large hi)

theorem height_small (h : P.small i) : ⟪P.points i,axis 2⟫_ℝ = 0 := by
  rw [P.points_small h,real_inner_smul_left,horizontal_plane,mul_zero]

theorem upper_small (h : P.small i) : ⟪P.points P.upper,P.points i⟫_ℝ = 0 := by
  rw [real_inner_comm,P.points_upper,vertical,real_inner_smul_right,P.height_small h,mul_zero]

theorem lower_pivot : ⟪P.points P.lower,P.points P.pivot⟫_ℝ ≠ 0 := by
  have h (i : Fin n) (hi : P.small i) : 0 < ⟪P.side i,P.points P.pivot⟫_ℝ := by
    rw [side,ite_eq_left hi,P.points_small P.pivot_small,real_inner_smul_left,real_inner_smul_right]
    exact mul_pos (radius_pos P.positive _) (mul_pos (radius_pos P.positive _)
      (horizontal_pos (P.range _) (P.range _)))
  have ht : 0 < ∑ i, ⟪P.side i,P.points P.pivot⟫_ℝ := by
    refine sum_pos' (fun i _ => ?_) ⟨P.pivot,mem_univ _,h _ P.pivot_small⟩
    by_cases hi : P.small i
    · exact (h _ hi).le
    simp [side,hi]
  rw [P.points_lower,balance,inner_neg_left,inner_add_left,sum_inner,← P.points_upper,
    P.upper_small P.pivot_small,add_zero]
  exact neg_ne_zero.mpr ht.ne'

end Polygon
end QG.Approximation
