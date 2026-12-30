import QG.Scalar.Scattering.Trees.Expansion.DatedPathLayer

/-! A uniform column expansion with its free term and order budget.
Pairing two such expansions requires each product only through total
weight d, even if the coefficients depend on the scale and both dates. -/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

variable {E : Type} [NormedAddCommGroup E]

structure DatedExpansion (d : ℕ) (r K : ℝ) (u v : E) (a : ℕ → E) : Prop where
  base : a 0 = v
  price : ∀ k ≤ d, ‖a k‖ ≤ r^k * K
  error : ‖u - ∑ k ∈ range (d+1), a k‖ ≤ r^(d+1) * K

namespace DatedExpansion

variable {d : ℕ} {r K L : ℝ} {u v x y : E} {a b : ℕ → E}

theorem mono (h : DatedExpansion d r K u v a) (hr : 0 ≤ r) (hle : K ≤ L) :
    DatedExpansion d r L u v a :=
  ⟨h.base, fun k hk => (h.price k hk).trans
    (mul_le_mul_of_nonneg_left hle (pow_nonneg hr k)),
    h.error.trans (mul_le_mul_of_nonneg_left hle (pow_nonneg hr _))⟩

theorem constant (d : ℕ) (hr : 0 ≤ r) (hu : ‖u‖ ≤ K) :
    DatedExpansion d r K u u (fun k => if k = 0 then u else 0) := by
  have hK := (norm_nonneg _).trans hu
  refine ⟨ite_eq_left rfl, ?_, ?_⟩
  · intro k _
    by_cases hk : k = 0
    · simpa only [hk, ite_true, pow_zero, one_mul] using hu
    · rw [ite_eq_right hk, norm_zero]
      positivity
  · simp only [sum_ite_eq', mem_range, Nat.succ_pos, ite_true, sub_self, norm_zero]
    positivity

private theorem subtotal (h : DatedExpansion d r K u v a) (hr : 0 ≤ r)
    (hr' : r ≤ 1) {i : ℕ} (hi : i ≤ d) :
    ‖∑ k ∈ range (i+1), a k‖ ≤ ((d : ℝ)+1) * K := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (h.price 0 (Nat.zero_le _))
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (i+1), K := sum_le_sum fun k hk =>
      (h.price k (by have := mem_range.mp hk; omega)).trans
        (mul_le_of_le_one_left hK (pow_le_one₀ hr hr'))
    _ ≤ _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; gcongr

private theorem omitted (h : DatedExpansion d r K u v a) (hr : 0 ≤ r)
    (hr' : r ≤ 1) {i : ℕ} (hi : i ≤ d) :
    ‖u - ∑ k ∈ range (i+1), a k‖ ≤ r^(i+1) * (((d : ℝ)+2) * K) := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (h.price 0 (Nat.zero_le _))
  have hcut : range (i+1) ⊆ range (d+1) := range_mono (Nat.succ_le_succ hi)
  let J := range (d+1) \ range (i+1)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ k ∈ range (d+1), a k) _).trans ?_
  rw [← sum_sdiff_eq_sub hcut]
  have hc : J.card ≤ d+1 := (card_le_card sdiff_subset).trans_eq (card_range _)
  calc
    _ ≤ r^(i+1) * K + ∑ _ ∈ J, r^(i+1) * K := by
      refine add_le_add (h.error.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr' (Nat.succ_le_succ hi)) hK))
        ((norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_))
      obtain ⟨hk₁,hk₂⟩ := mem_sdiff.mp hk
      exact (h.price k (Nat.le_of_lt_succ (mem_range.mp hk₁))).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr'
          (Nat.le_of_not_lt (mt mem_range.mpr hk₂))) hK)
    _ ≤ r^(i+1) * K + ((d : ℝ)+1) * (r^(i+1) * K) := by
      rw [sum_const, nsmul_eq_mul, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
      gcongr
    _ = _ := by ring

variable [InnerProductSpace ℂ E]

/-- The terms of positive total degree through d, in the order of
the scalar and tensor columns on the right and left respectively. -/
def correction (d : ℕ) (a b : ℕ → E) : ℂ :=
  (∑ i ∈ range (d+1), ∑ j ∈ range (d-i+1), ⟪b j, a i⟫_ℂ) - ⟪b 0, a 0⟫_ℂ

theorem pair (h : DatedExpansion d r K u v a) (g : DatedExpansion d r L x y b)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ‖(⟪x,u⟫_ℂ - ⟪y,v⟫_ℂ) - correction d a b‖ ≤
      (((d : ℝ)+2)^2 * K * L) * r^(d+1) := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (h.price 0 (Nat.zero_le _))
  have hL : 0 ≤ L := by simpa using (norm_nonneg _).trans (g.price 0 (Nat.zero_le _))
  let A := ∑ i ∈ range (d+1), a i
  have hx : ‖x‖ ≤ ((d : ℝ)+2) * L := by
    refine (norm_le_norm_sub_add x (∑ j ∈ range (d+1), b j)).trans ?_
    calc
      _ ≤ L + ((d : ℝ)+1) * L :=
        add_le_add (g.error.trans (mul_le_of_le_one_left hL (pow_le_one₀ hr hr')))
          (g.subtotal hr hr' le_rfl)
      _ = _ := by ring
  rw [correction, h.base, g.base, sub_sub_sub_cancel_right]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪x,A⟫_ℂ _).trans ?_
  let C := ((d : ℝ)+2) * K * L * r^(d+1)
  calc
    _ ≤ C + ∑ _ ∈ range (d+1), C := by
      refine add_le_add ?_ ?_
      · rw [← inner_sub_right]
        refine (norm_inner_le_norm _ _).trans ((mul_le_mul hx h.error
          (norm_nonneg _) (by positivity)).trans_eq ?_)
        unfold C
        ring
      · rw [show ⟪x,A⟫_ℂ = ∑ i ∈ range (d+1), ⟪x,a i⟫_ℂ from inner_sum _ _ _,
          ← sum_sub_distrib]
        refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
        have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
        rw [← sum_inner, ← inner_sub_left]
        refine (norm_inner_le_norm _ _).trans
          ((mul_le_mul (g.omitted hr hr' (Nat.sub_le d i)) (h.price i hi')
            (norm_nonneg _) (by positivity)).trans_eq ?_)
        unfold C
        rw [show d+1 = d-i+1+i by omega, pow_add]
        ring
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      unfold C
      ring

end DatedExpansion
end QG.Scalar.Scattering
