import QG.Approximation.Symbols.Perturbation

/-! Stability of the eighth moment. Subtract just the finite perturbation of the actual minimizer, then test optimality with a net for this new input. -/

noncomputable section
open Set Submodule
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel

variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable {L : V →ₗ[ℝ] Slice} {a b : ℕ → V}

def Best (L : V →ₗ[ℝ] Slice) (b : ℕ → V) (n : ℕ) (f p : V) : Prop :=
  p ∈ span ℝ (b '' Iio n) ∧ ∀ q ∈ span ℝ (b '' Iio n),
    ‖flatMap L (f-p)‖ ≤ ‖flatMap L (f-q)‖

theorem Best.norm_le {n : ℕ} {f p : V} (h : Best L b n f p) :
    ‖flatMap L p‖ ≤ 2 * control (L f) := by
  have h0 := h.2 0 (zero_mem _)
  rw [sub_zero, map_sub, norm_sub_rev] at h0
  linarith [norm_sub_norm_le (flatMap L p) (flatMap L f),
    show ‖flatMap L f‖ ≤ control (L f) from norm_le_control _]

def boundMoment (A : ℝ) : ℝ :=
  5^8 * (3 * ((3 * A + 1) * Real.sqrt (4 * tailMass)))^2 + (3 * A + 1)^2 * tailMass

namespace Perturbation

variable (h : Perturbation L a b)
include h

theorem best_compare {n : ℕ} {f w : V} (hb : Best L b n f (move L a b n w))
    {y : V} (hy : y ∈ span ℝ (a '' Iio n)) :
    ‖flatMap L (f - move L a b n w)‖ ≤
      3 * ‖flatMap L (f - increment L a b n w - y)‖ := by
  have hq := hb.2 (move L a b n y) ((h.move_span n) ▸
    (show move L a b n y ∈ (span ℝ (a '' Iio n)).map (move L a b n) from ⟨y,hy,rfl⟩))
  let z := f - increment L a b n w
  have hy' : f - move L a b n y = z - y + increment L a b n (w-y) := by
    rw [map_sub]
    change f - (y + increment L a b n y) = _
    unfold z
    abel
  have hw : w-y = z - y - (f - move L a b n w) := by
    change w-y = z - y - (f - (w + increment L a b n w))
    unfold z
    abel
  have ht := h.increment_norm n (w-y)
  conv_rhs at ht => rw [hw, map_sub]
  rw [hy', map_add] at hq
  have hu := (norm_sub_le (flatMap L (z-y)) (flatMap L (f - move L a b n w)))
  change _ ≤ 3 * ‖flatMap L (z-y)‖
  linarith [norm_add_le (flatMap L (z-y)) (flatMap L (increment L a b n (w-y)))]

theorem bound (hl : LocalizedList L a) :
    ∃ M : ℕ, ∀ n, M ≤ n → ∀ (f p : V) (A : ℝ), control (L f) ≤ A → Best L b n f p →
      sliceMoment 8 (L (f-p)) ≤ boundMoment A := by
  obtain ⟨M,hM⟩ := hl
  refine ⟨M,fun n hn f p A ha hb => ?_⟩
  obtain ⟨R,hR,hs,hnet⟩ := hM n hn
  have hp := hb.1
  rw [← h.move_span] at hp
  obtain ⟨w,hw,rfl⟩ := hp
  let z := f - increment L a b n w
  have hz : control (L z) ≤ 3 * A + 1 := by
    rw [show L z = L f - L (increment L a b n w) from map_sub _ _ _]
    refine (map_sub_le_add _ _ _).trans ?_
    linarith [hb.norm_le, h.move_lower n w, h.increment_control n w]
  obtain ⟨y,hy,hy'⟩ := hnet z (3 * A + 1) (by linarith [apply_nonneg control (L f)]) hz
  have he : L (f - move L a b n w) = L z - L w := by
    rw [← map_sub]
    congr 1
    change f - (w + increment L a b n w) = f - increment L a b n w - w
    abel
  have hh := h.best_compare hb hy
  change ‖inL2 (L (f - move L a b n w))‖ ≤ 3 * ‖inL2 (L (z-y))‖ at hh
  rw [he] at hh ⊢
  have hl2 : R^4 * ‖inL2 (L z - L w)‖ ≤ 3 * ((3*A+1) * Real.sqrt (4 * tailMass)) := by
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ R^4)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hy' (by norm_num)
  apply (supported_moment hR (v := L z) (hs w hw)).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl2 2)
    (by positivity)) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (apply_nonneg _ _) hz 2) tailMass_nonneg)

end Perturbation
end QG.Approximation
