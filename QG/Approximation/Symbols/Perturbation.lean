import QG.Approximation.Symbols.Nets

/-! Uniform control under small perturbations. Work with finite maps even for a perturbation at every index. -/

noncomputable section
open Set Submodule
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel

variable {V : Type} [AddCommGroup V] [Module ℝ V]

abbrev flatMap (L : V →ₗ[ℝ] Slice) : V →ₗ[ℝ] SliceL2 := inL2.toLinearMap.comp L

structure Perturbation (L : V →ₗ[ℝ] Slice) (a b : ℕ → V) : Prop where
  orthogonal : Orthonormal ℝ (flatMap L ∘ a)
  small : ∀ n, (∑ i ∈ Finset.range n, control (L (b i - a i))) ≤ 1/2

def increment (L : V →ₗ[ℝ] Slice) (a b : ℕ → V) (n : ℕ) : V →ₗ[ℝ] V :=
  ∑ i ∈ Finset.range n, (((innerₗ SliceL2 (flatMap L (a i))).comp
    (flatMap L)).smulRight (b i - a i))

def move (L : V →ₗ[ℝ] Slice) (a b : ℕ → V) (n : ℕ) : V →ₗ[ℝ] V :=
  LinearMap.id + increment L a b n

theorem increment_apply (L : V →ₗ[ℝ] Slice) (a b : ℕ → V) (n : ℕ) (v : V) :
    increment L a b n v = ∑ i ∈ Finset.range n,
      ⟪flatMap L (a i), flatMap L v⟫_ℝ • (b i - a i) := by
  rw [increment, LinearMap.sum_apply]
  rfl

namespace Perturbation
variable {L : V →ₗ[ℝ] Slice} {a b : ℕ → V} (h : Perturbation L a b)
include h

theorem move_axis {n i : ℕ} (hi : i < n) : move L a b n (a i) = b i := by
  have ho (j : ℕ) : ⟪flatMap L (a j), flatMap L (a i)⟫_ℝ =
      if j = i then 1 else 0 := orthonormal_iff_ite.mp h.orthogonal j i
  change a i + increment L a b n (a i) = _
  rw [increment_apply]
  simp only [ho, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_range,
    ite_eq_left hi, add_sub_cancel]

theorem move_span (n : ℕ) :
    (span ℝ (a '' Iio n)).map (move L a b n) = span ℝ (b '' Iio n) := by
  rw [map_span, image_image]
  exact congrArg (span ℝ) (image_congr fun _ hi => h.move_axis hi)

theorem increment_control (n : ℕ) (v : V) :
    control (L (increment L a b n v)) ≤ ‖flatMap L v‖ / 2 := by
  rw [increment_apply, map_sum]
  have hsum (s : Finset ℕ) :
      control (∑ i ∈ s, L (⟪flatMap L (a i), flatMap L v⟫_ℝ • (b i - a i))) ≤
        ‖flatMap L v‖ * ∑ i ∈ s, control (L (b i - a i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, mul_add]
      refine (map_add_le_add control _ _).trans (add_le_add ?_ ih)
      rw [map_smul, map_smul_eq_mul, Real.norm_eq_abs]
      have hb := abs_real_inner_le_norm (flatMap L (a i)) (flatMap L v)
      rw [show ‖flatMap L (a i)‖ = 1 from h.orthogonal.norm_eq_one i, one_mul] at hb
      exact mul_le_mul_of_nonneg_right hb (apply_nonneg _ _)
  exact (hsum _).trans ((mul_le_mul_of_nonneg_left (h.small n) (norm_nonneg _)).trans
    (by rw [mul_one_div]))

theorem increment_norm (n : ℕ) (v : V) :
    ‖flatMap L (increment L a b n v)‖ ≤ ‖flatMap L v‖ / 2 :=
  (norm_le_control _).trans (h.increment_control n v)

theorem move_lower (n : ℕ) (v : V) :
    ‖flatMap L v‖ ≤ 2 * ‖flatMap L (move L a b n v)‖ := by
  have ht := norm_sub_norm_le (flatMap L v) (flatMap L (move L a b n v))
  change _ ≤ ‖flatMap L v - flatMap L (v + increment L a b n v)‖ at ht
  rw [map_add, sub_add_cancel_left, norm_neg] at ht
  linarith [h.increment_norm n v]

theorem move_injective (hL : Function.Injective L) (n : ℕ) :
    Function.Injective (move L a b n) := by
  intro v w he
  have hb := h.move_lower n (v-w)
  rw [map_sub (move _ _ _ _), he, sub_self, map_zero, norm_zero, mul_zero] at hb
  exact (inL2_injective.comp hL) (sub_eq_zero.mp
    ((map_sub (flatMap L) v w).symm.trans (norm_le_zero_iff.mp hb)))

theorem independent (hL : Function.Injective L) : LinearIndependent ℝ b := by
  have ha := LinearIndependent.of_comp (flatMap L) h.orthogonal.linearIndependent
  refine linearIndependent_iff_finset_linearIndependent.mpr fun s => ?_
  obtain ⟨n,hn⟩ := s.exists_nat_subset_range
  have he : b ∘ (Subtype.val : s → ℕ) = move L a b n ∘ (a ∘ (Subtype.val : s → ℕ)) :=
    funext fun i => (h.move_axis (Finset.mem_range.mp (hn i.property))).symm
  rw [he]
  exact (ha.comp _ Subtype.val_injective).map' _
    (LinearMap.ker_eq_bot.mpr (h.move_injective hL n))

end Perturbation
end QG.Approximation
