import QG.ScalarModel.Shares

/-! The uncorrected tail after expansion in the entire faulty bands. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Shares

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Keep all coherent error terms until summing those supported on more
than the common correctable number of bands. -/
theorem uncorrected_bands_le {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    (term : Finset (Fin s) → E) {ε : ℝ} (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (bound : ∀ A : Finset (Fin s), s/80 < A.card → ‖term A‖ ≤ ε^A.card) :
    ‖∑ A : Finset (Fin s) with s/80 < A.card, term A‖ ≤
      2^s * ε^(s/80+1) := by
  let bad := Finset.univ.filter (fun A : Finset (Fin s) => s/80 < A.card)
  have hcard : bad.card ≤ 2^s := by
    simpa only [Fintype.card_finset,Fintype.card_fin] using Finset.card_le_univ bad
  calc
    _ ≤ ∑ A ∈ bad, ‖term A‖ := norm_sum_le _ _
    _ ≤ ∑ _A ∈ bad, ε^(s/80+1) := by
      refine Finset.sum_le_sum fun A hA => ?_
      have h : s/80 < A.card := (Finset.mem_filter.mp hA).2
      exact (bound A h).trans (pow_le_pow_of_le_one hε.1 hε.2 h)
    _ = (bad.card:ℝ)*ε^(s/80+1) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hε.1 _)

private theorem band_tail_le {s p : ℕ} {D N : ℝ} (hD : 0 ≤ D) (hN : 1 ≤ N)
    (hLarge : (2^80 * D)^2 ≤ N) (hCount : 2*p ≤ s/80+1) :
    2^s*(D/N)^(s/80+1) ≤ (N^p)⁻¹ := by
  let d := 2^80 * D
  let q := s/80+1
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hd : 0 ≤ d := by unfold d; positivity
  have hq : s ≤ 80*q := by unfold q; omega
  have h₁ : d/N ≤ 1 := (div_le_one hn).mpr (by
    change d^2 ≤ N at hLarge
    nlinarith [sq_nonneg (d-1)])
  have h₂ : (d/N)^2 ≤ N⁻¹ := by
    rw [div_pow,div_le_iff₀ (by positivity : 0 < N^2)]
    rwa [show N⁻¹*N^2 = N by field_simp]
  calc
    _ ≤ 2^(80*q)*(D/N)^q :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hq) (by positivity)
    _ = (d/N)^q := by rw [pow_mul,← mul_pow,← mul_div_assoc]
    _ ≤ (d/N)^(2*p) := pow_le_pow_of_le_one (div_nonneg hd hn.le) h₁ hCount
    _ = ((d/N)^2)^p := pow_mul _ _ _
    _ ≤ (N⁻¹)^p := pow_le_pow_left₀ (sq_nonneg _) h₂ _
    _ = _ := inv_pow _ _

/-- The exact floor in the outer code gives rapid decay for each
fixed constant in the single-band bound D/N. -/
theorem uncorrected_bands_rapid {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {D : ℝ} (hD : 0 ≤ D) :
    rapid atTop (fun n => N n) (fun n => 2^(s n)*(D/N n)^(s n/80+1)) := by
  intro p _
  let k := ⌈p⌉₊
  refine ⟨1,zero_lt_one,?_⟩
  have grow : Tendsto (fun n => (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  filter_upwards [grow.eventually_ge_atTop 1, grow.eventually_ge_atTop ((2^80*D)^2),
    hs.eventually_ge_atTop (160*k)] with n hn hLarge hCount
  simp only [one_mul,abs_of_nonneg (show 0 ≤ (2:ℝ)^(s n)*(D/N n)^(s n/80+1) by positivity),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  refine (band_tail_le (s := s n) (p := k) hD hn hLarge (by omega)).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_neg (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (Nat.le_ceil p))

end QG.Scalar.Measurements.Stations
