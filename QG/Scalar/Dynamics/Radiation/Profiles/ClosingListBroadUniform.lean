import QG.Scalar.Fields.Newton.Profiles.NewtonProfileRight

/-! Passing from sequential to uniform estimates and summing over broad shells. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.BH (r)

set_option autoImplicit false

theorem broad_uniform {ι : Type*} (A T : ℕ → ι → Prop)
    (h : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ i : ℕ → ι,
      (∀ n, A (φ n) (i n)) → ∀ᶠ n in atTop, T (φ n) (i n)) :
    ∀ᶠ n in atTop, ∀ i : ι, A n i → T n i := by
  classical
  by_contra hFail
  have hBad (n : ℕ) : ∃ k : ℕ, ∃ i : ι, n ≤ k ∧ A k i ∧ ¬ T k i := by
    obtain ⟨k, hk, hK⟩ := frequently_atTop.mp (not_eventually.mp hFail) n
    obtain ⟨i, hi⟩ := not_forall.mp hK
    exact ⟨k, i, hk, (not_imp.mp hi).1, (not_imp.mp hi).2⟩
  choose φ i hφ hA hT using hBad
  have hTop : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨n, hn⟩ := (h φ hTop i hA).exists
  exact hT n hn

theorem broad_sum_price {H : Hilbert} :
    ∀ᶠ L : ℝ in atTop, ∀ (d : ℕ) (s : Finset ℕ), (∀ i ∈ s, r (d+i) ≤ L^32) →
      ∀ (x y : ℕ → H.E) {R D : ℝ}, 1 ≤ R → 0 ≤ D →
      (∀ i ∈ s, ‖x i-y i‖ ≤ L^(-931/1000 : ℝ)*R^(3/2 : ℝ)*D) →
      ‖∑ i ∈ s, x i - ∑ i ∈ s, y i‖ ≤ L^(-9305/10000 : ℝ)*R^(3/2 : ℝ)*D := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    newton_profile_cardinality (by norm_num : (0 : ℝ) < 1/2000)] with L hL hCard
  intro d s hs x y R D hR hD hPrice
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hTerm : 0 ≤ L^(-931/1000 : ℝ)*R^(3/2 : ℝ)*D := by
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hL₀.le _)
      (Real.rpow_nonneg (zero_le_one.trans hR) _)) hD
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, ‖x i-y i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, L^(-931/1000 : ℝ)*R^(3/2 : ℝ)*D := Finset.sum_le_sum hPrice
    _ = (s.card : ℝ)*(L^(-931/1000 : ℝ)*R^(3/2 : ℝ)*D) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ L^(1/2000 : ℝ)*(L^(-931/1000 : ℝ)*R^(3/2 : ℝ)*D) :=
      mul_le_mul_of_nonneg_right (hCard d s hs) hTerm
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hL₀]; norm_num

end QG.Scalar.Dynamics.Radiation
