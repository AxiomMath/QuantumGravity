import QG.Scalar.Scattering.LateTime.Waves.LateInsertTaylor

/-! Separate the constant and linear pairings in the physical Taylor polynomial. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

theorem late_taylor_split {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {d : ActiveBands.Data} {B : ℝ} {ϑ : LogMass.Cutoff}
    (G : LowerClockGatedOperator p A ϑ d B) (N k : ℕ) (hk : 2 ≤ k) (s t : ℝ) (u v : x.H.E)
    {Y : ℝ} (hY : 0 ≤ Y)
    (h : ∀ i < k, ∀ j < k, 2 ≤ i+j →
      ‖⟪lateProduct G N k s j v, lateProduct G N k t i u⟫_ℂ‖ ≤ Y) :
    ‖⟪lateTaylor G N k s v,lateTaylor G N k t u⟫_ℂ - ⟪v,u⟫_ℂ -
      (⟪v,lateProduct G N k t 1 u⟫_ℂ + ⟪lateProduct G N k s 1 v,u⟫_ℂ)‖ ≤ (k:ℝ)^2 * Y := by
  let S := Finset.range k ×ˢ Finset.range k
  let low (z : ℕ × ℕ) : Prop := z.1 + z.2 < 2
  let F (z : ℕ × ℕ) : ℂ :=
    ⟪((z.2.factorial : ℝ)⁻¹) • lateProduct G N k s z.2 v,
      ((z.1.factorial : ℝ)⁻¹) • lateProduct G N k t z.1 u⟫_ℂ
  have hinner : ⟪lateTaylor G N k s v,lateTaylor G N k t u⟫_ℂ = ∑ z ∈ S, F z := by
    unfold lateTaylor
    rw [inner_sum]
    simp only [sum_inner]
    change (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, F (i,j)) = ∑ z ∈ S, F z
    exact (Finset.sum_product _ _ F).symm
  have hsmall : S.filter low = ({(0,0),(1,0),(0,1)} : Finset (ℕ × ℕ)) := by
    ext ⟨i,j⟩
    simp only [S, low, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have hz (a : ℝ) (y : x.H.E) : lateProduct G N k a 0 y = y := by
    rw [lateProduct, orderedEndProduct, one_apply_eq_self]
  have hlow : (∑ z ∈ S.filter low, F z) =
      ⟪v,u⟫_ℂ + (⟪v,lateProduct G N k t 1 u⟫_ℂ + ⟪lateProduct G N k s 1 v,u⟫_ℂ) := by
    rw [hsmall, Finset.sum_insert (by decide : (0,0) ∉ ({(1,0),(0,1)} : Finset (ℕ × ℕ))),
      Finset.sum_insert (by decide : (1,0) ∉ ({(0,1)} : Finset (ℕ × ℕ))), Finset.sum_singleton]
    simp only [F, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, hz]
  have hrem :
      ⟪lateTaylor G N k s v,lateTaylor G N k t u⟫_ℂ - ⟪v,u⟫_ℂ -
        (⟪v,lateProduct G N k t 1 u⟫_ℂ + ⟪lateProduct G N k s 1 v,u⟫_ℂ) =
          ∑ z ∈ S.filter (fun z => ¬low z), F z := by
    rw [hinner, ← Finset.sum_filter_add_sum_filter_not S low F, hlow]
    abel
  have hweight (j : ℕ) : ‖((j.factorial : ℝ)⁻¹)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    apply inv_le_one_of_one_le₀
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos j)
  have hterm (z : ℕ × ℕ) (hz : z ∈ S.filter (fun z => ¬low z)) : ‖F z‖ ≤ Y := by
    have hz' : (z.1 < k ∧ z.2 < k) ∧ 2 ≤ z.1+z.2 := by
      simpa only [S, low, Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_lt] using hz
    have hpair := h z.1 hz'.1.1 z.2 hz'.1.2 hz'.2
    dsimp only [F]
    rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, norm_smul, norm_smul]
    exact (mul_le_mul (hweight z.2)
      (mul_le_mul (hweight z.1) hpair (norm_nonneg _) zero_le_one)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).trans_eq
        (by simp)
  rw [hrem]
  calc
    _ ≤ ∑ z ∈ S.filter (fun z => ¬low z), ‖F z‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ S.filter (fun z => ¬low z), Y := Finset.sum_le_sum hterm
    _ = ((S.filter (fun z => ¬low z)).card : ℝ) * Y := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hY
      have hcard : (S.filter (fun z => ¬low z)).card ≤ k^2 :=
        (Finset.card_filter_le _ _).trans_eq (by simp [S, Finset.card_product, pow_two])
      exact_mod_cast hcard

end QG.Scalar.Scattering
