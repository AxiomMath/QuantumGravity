import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel

/-! The strong output weight may move to a different leg from the
Hamiltonian radius multiplier. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.WhiteSymbol
open private strongWeight strongWeight_pos strongWeight_triangle shearShell shearShell_measurable
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel

/-- The old Hamiltonian output radius belongs to slot `i`. The strong
adjoint output is slot two in the new ordering. -/
def trialStrongAdjointSymbol (i : Fin 3) (T : Shell 3 → Spins 3 → ℂ) (k : Shell 3)
    (a : Spins 3) : ℂ :=
  shearShell.indicator (fun q => (↑(‖q i‖ * strongWeight (q 2) /
    (strongWeight (q 0) * strongWeight (q 1))) : ℂ) * T q a) k

theorem trialStrongAdjointSymbol_measurable (i : Fin 3) {T : Shell 3 → Spins 3 → ℂ}
    (hT : ∀ a, Measurable (fun k => T k a)) (a : Spins 3) :
    Measurable (fun k => trialStrongAdjointSymbol i T k a) := by
  unfold trialStrongAdjointSymbol strongWeight
  exact (Measurable.mul (by fun_prop) (hT a)).indicator shearShell_measurable

private theorem radiusProduct_bound {x y z q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hxy : x ≤ y) (hxz : x ≤ z)
    (hyx : y ≤ x + z) (hzx : z ≤ x + y) (hmax : q ≤ max y z) :
    q * (x + y + z) ≤ 6 * (y * z) := by
  rcases le_total y z with h | h
  · rw [max_eq_right h] at hmax
    calc
      _ ≤ z * (3 * z) := mul_le_mul hmax (by linarith) (by positivity) hz
      _ ≤ z * (6 * y) := mul_le_mul_of_nonneg_left (by linarith) hz
      _ = _ := by ring
  · rw [max_eq_left h] at hmax
    calc
      _ ≤ y * (3 * y) := mul_le_mul hmax (by linarith) (by positivity) hy
      _ ≤ y * (6 * z) := mul_le_mul_of_nonneg_left (by linarith) hy
      _ = _ := by ring

/-- For any location of the Hamiltonian radius and of the smallest
momentum, the adjoint symbol is dominated by the same (L²(d³k))
radial factor on that smallest leg. -/
theorem trialStrongAdjointSymbol_bound {T : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ k, (∀ i, k i ≠ 0) → ∀ a, ‖T k a‖ ≤ C * (∑ i, ‖k i‖) / ∏ i, ‖k i‖)
    (k : Shell 3) (a : Spins 3) (i s : Fin 3) (hmin : ∀ j, ‖k s‖ ≤ ‖k j‖) :
    ‖trialStrongAdjointSymbol i T k a‖ ≤ 24 * C * trialShearLegWeight (k s) := by
  by_cases hk : k ∈ shearShell
  · have hr (j : Fin 3) : 0 < ‖k j‖ := norm_pos_iff.mpr (hk.2 j)
    have hsum : k 0 + k 1 + k 2 = 0 := hk.1
    have ht₂ : ‖k 2‖ ≤ ‖k 0‖ + ‖k 1‖ := by
      have he : k 2 = -(k 0 + k 1) := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
      rw [he, norm_neg]
      exact norm_add_le _ _
    have ht₁ : ‖k 1‖ ≤ ‖k 0‖ + ‖k 2‖ := by
      have he : k 1 = -(k 0 + k 2) := by
        apply eq_neg_of_add_eq_zero_left
        convert hsum using 1
        abel
      rw [he, norm_neg]
      exact norm_add_le _ _
    have ht₀ : ‖k 0‖ ≤ ‖k 1‖ + ‖k 2‖ := by
      have he : k 0 = -(k 1 + k 2) := by
        apply eq_neg_of_add_eq_zero_left
        convert hsum using 1
        abel
      rw [he, norm_neg]
      exact norm_add_le _ _
    have hw (j : Fin 3) : strongWeight (k s) ≤ strongWeight (k j) := by
      unfold strongWeight
      exact add_le_add_right (pow_le_pow_left₀ (hr s).le (hmin j) 2) 1
    have hw₂ : strongWeight (k 2) * strongWeight (k s) ≤
        4 * (strongWeight (k 0) * strongWeight (k 1)) := by
      rcases le_total ‖k 0‖ ‖k 1‖ with h | h
      · exact (mul_le_mul (strongWeight_triangle ht₂ h) (hw 0)
          (strongWeight_pos _).le (by positivity [strongWeight_pos (k 1)])).trans_eq (by ring)
      · exact (mul_le_mul (strongWeight_triangle (by rwa [add_comm]) h) (hw 1)
          (strongWeight_pos _).le (by positivity [strongWeight_pos (k 0)])).trans_eq (by ring)
    have hp : ‖k i‖ * (∑ j, ‖k j‖) * ‖k s‖ ≤ 6 * (∏ j, ‖k j‖) := by
      rw [Fin.sum_univ_three, Fin.prod_univ_three]
      fin_cases s
      · have hmax : ‖k i‖ ≤ max ‖k 1‖ ‖k 2‖ := by
          fin_cases i
          · exact (hmin 1).trans (le_max_left _ _)
          · exact le_max_left _ _
          · exact le_max_right _ _
        have h := radiusProduct_bound (hr 0).le (hr 1).le (hr 2).le
          (hmin 1) (hmin 2) ht₁ ht₂ hmax
        exact (mul_le_mul_of_nonneg_right h (hr 0).le).trans_eq (by ring)
      · have hmax : ‖k i‖ ≤ max ‖k 0‖ ‖k 2‖ := by
          fin_cases i
          · exact le_max_left _ _
          · exact (hmin 0).trans (le_max_left _ _)
          · exact le_max_right _ _
        have h := radiusProduct_bound (hr 1).le (hr 0).le (hr 2).le
          (hmin 0) (hmin 2) (by simpa [add_comm] using ht₀) (by simpa [add_comm] using ht₂) hmax
        rw [show ‖k 0‖ + ‖k 1‖ + ‖k 2‖ = ‖k 1‖ + ‖k 0‖ + ‖k 2‖ by ring]
        exact (mul_le_mul_of_nonneg_right h (hr 1).le).trans_eq (by ring)
      · have hmax : ‖k i‖ ≤ max ‖k 0‖ ‖k 1‖ := by
          fin_cases i
          · exact le_max_left _ _
          · exact le_max_right _ _
          · exact (hmin 0).trans (le_max_left _ _)
        have h := radiusProduct_bound (hr 2).le (hr 0).le (hr 1).le
          (hmin 0) (hmin 1) (by simpa [add_comm] using ht₀) (by simpa [add_comm] using ht₁) hmax
        rw [show ‖k 0‖ + ‖k 1‖ + ‖k 2‖ = ‖k 2‖ + ‖k 0‖ + ‖k 1‖ by ring]
        exact (mul_le_mul_of_nonneg_right h (hr 2).le).trans_eq (by ring)
    have hprod : 0 < ∏ j, ‖k j‖ := Finset.prod_pos fun j _ => hr j
    have hweights : 0 < strongWeight (k 0) * strongWeight (k 1) :=
      mul_pos (strongWeight_pos _) (strongWeight_pos _)
    have hleg : 0 < ‖k s‖ * strongWeight (k s) := mul_pos (hr s) (strongWeight_pos _)
    rw [trialStrongAdjointSymbol, indicator_of_mem hk, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (mul_nonneg (hr i).le (strongWeight_pos _).le) hweights.le)]
    refine (mul_le_mul_of_nonneg_left (hT k hk.2 a) (by positivity [strongWeight_pos (k 2)])).trans ?_
    rw [trialShearLegWeight]
    change _ ≤ 24 * C * (‖k s‖ * strongWeight (k s))⁻¹
    rw [← div_eq_mul_inv, div_mul_div_comm, div_le_div_iff₀ (mul_pos hweights hprod) hleg]
    have hm := mul_le_mul hp hw₂ (mul_nonneg (strongWeight_pos _).le (strongWeight_pos _).le)
      (mul_nonneg (by norm_num) hprod.le)
    convert mul_le_mul_of_nonneg_left hm hC using 1 <;> ring
  · rw [trialStrongAdjointSymbol, indicator_of_notMem hk, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hC) (trialShearLegWeight_nonneg _)

end QG.Scalar.Scattering
