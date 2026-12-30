import QG.Scalar.Integration.Placement.RegisteredReserveWaves

/-! The hard-bin and spare-patch supports give the two reserve tests for copies. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredPrincipalVacancies

open ScalarModel ScalarModel.BH
open Canonical.BindingRanges (centred shape)
open Canonical.BodyPlacement (Supported)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {v : x.H.E} {M t b : ℝ}

private theorem bin_hard_leg {n : ℕ} (k : Shell n) (hn : 7 ≤ n)
    (recoil : ‖Body.momentum c k‖ ≤ Body.energy c k / 10)
    (large : ∃ i, (1/10 : ℝ) ≤ ‖shape k i‖) :
    ∃ i, (1/20 : ℝ) * Body.energy c k ≤ frequency c (k i) := by
  obtain ⟨i, hi⟩ := large
  let N : ℝ := n
  let a : Space3 := N⁻¹ • ∑ j, k j
  let S := ∑ j, ‖centred k j‖
  let D := ∑ j, ‖k j‖
  have hN : 7 ≤ N := by
    change (7 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hN₀ : 0 < N := by linarith only [hN]
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hEnergy : Body.energy c k = c.length * D := by
    simp only [Body.energy, frequency, Finset.mul_sum, D]
  have hMomentum : ‖∑ j, k j‖ ≤ D / 10 := by
    rw [Body.momentum, hEnergy, norm_smul, Real.norm_of_nonneg hLength.le, mul_div_assoc]
      at recoil
    exact le_of_mul_le_mul_left recoil hLength
  have hMean : N * ‖a‖ ≤ D / 10 := by
    rw [show ‖a‖ = N⁻¹ * ‖∑ j, k j‖ by
      simp only [a, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN₀.le)],
      ← mul_assoc, mul_inv_cancel₀ hN₀.ne', one_mul]
    exact hMomentum
  have hMeanSeven : 7 * ‖a‖ ≤ N * ‖a‖ :=
    mul_le_mul_of_nonneg_right hN (norm_nonneg _)
  have hSum : D ≤ S + N * ‖a‖ := calc
    D ≤ ∑ j, (‖centred k j‖ + ‖a‖) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [centred, a, N, sub_add_cancel] using norm_add_le (centred k j) a
    _ = S + N * ‖a‖ := by simp [Finset.sum_add_distrib, S, N, nsmul_eq_mul]
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => norm_nonneg (centred k j)
  have hS₀ : S ≠ 0 := by
    intro hz
    have hZero : shape k i = 0 := by
      change S⁻¹ • centred k i = 0
      rw [hz, inv_zero, zero_smul]
    rw [hZero, norm_zero] at hi
    norm_num at hi
  have hShape : S * ‖shape k i‖ = ‖centred k i‖ := by
    change S * ‖S⁻¹ • centred k i‖ = ‖centred k i‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS), ← mul_assoc,
      mul_inv_cancel₀ hS₀, one_mul]
  have hLarge : S * (1/10 : ℝ) ≤ ‖centred k i‖ :=
    (mul_le_mul_of_nonneg_left hi hS).trans_eq hShape
  have hLeg : ‖centred k i‖ ≤ ‖k i‖ + ‖a‖ := norm_sub_le _ _
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => norm_nonneg (k j)
  refine ⟨i, ?_⟩
  change (1/20 : ℝ) * Body.energy c k ≤ c.length * ‖k i‖
  rw [hEnergy, ← mul_assoc, mul_comm (1/20 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [hLarge, hLeg, hMean, hMeanSeven, hSum, hD]) hLength.le

/-- A hard bin with at least seven legs satisfies the reserve floor and
hard fraction and has zero amplitude in the scalar vacancy sectors. -/
theorem reserveWave_of_bin_support
    (support : Supported x v (fun n k _ => 7 ≤ n ∧ M ≤ Body.energy c k ∧
      ‖Body.momentum c k‖ ≤ Body.energy c k / 10 ∧ ∃ i, (1/10 : ℝ) ≤ ‖shape k i‖)) :
    ReserveWave x M t b v := by
  refine Or.inl ⟨?_, Or.inl ⟨?_, ?_⟩⟩
  · exact fun n => (support n).mono fun _ hk s hs => (hk s hs).2.1
  · intro n
    filter_upwards [support n] with k hk s hs
    obtain ⟨hn, _, recoil, large⟩ := hk s hs
    exact bin_hard_leg k hn recoil large
  · intro n hn
    filter_upwards [support n] with k hk
    exact not_ne_iff.mp fun hs => by
      have hCount := (hk _ hs).1
      omega

/-- A read on the designated five- or six-particle spare patch gives
the reserve floor directly from the patch's energy interval. -/
theorem reserveWave_of_spare_patch {I : Set ℝ} {a : ℕ × ℕ} (high : I ⊆ Ici M)
    (reads : (QG.Scalar.Binding.vacancyFramePatch x I (spareLabel a)).reads v) :
    ReserveWave x M t b v := by
  refine Or.inl ⟨?_, Or.inr ⟨I, a, reads⟩⟩
  intro n
  by_cases h5 : n = 5
  · subst n
    exact reads.2.1.mono fun _ hk s hs => high (hk s hs).1
  by_cases h6 : n = 6
  · subst n
    exact reads.2.2.mono fun _ hk s hs => high (hk s hs).1
  filter_upwards [reads.1 n h5 h6] with k hk s hs
  exact (hs (congrFun hk s)).elim

end QG.Scalar.Integration.RegisteredPrincipalVacancies
