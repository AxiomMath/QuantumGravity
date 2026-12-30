import QG.Canonical.ActiveBands
import QG.Scalar.Scattering.SoftLimits.Packets.Profiles

/-! A smooth partition in the squared angular separation, with the
canonical first band and exact dyadic widths. -/

noncomputable section

open Filter
open scoped Topology
namespace QG.Scalar.Scattering

open Canonical.ActiveBands

private theorem dyad_pos (k : ℕ) : 0 < dyad k := by
  unfold dyad
  positivity

private theorem dyad_succ (k : ℕ) : dyad (k + 1) = dyad k / 4 := by
  simp [dyad, pow_succ, div_eq_mul_inv]

private def angularBand : ℕ → ℝ → ℝ
  | 0 => step
  | k+1 => fun x => step (x / dyad (k+1)) - step (x / dyad k)

private theorem angularBand_nonneg (k : ℕ) (x : ℝ) : 0 ≤ angularBand k x := by
  cases k with
  | zero => exact Real.smoothTransition.nonneg _
  | succ k =>
    change 0 ≤ step (x / dyad (k+1)) - step (x / dyad k)
    by_cases hx : 0 ≤ x
    · apply sub_nonneg.mpr (step_mono _)
      exact div_le_div_of_nonneg_left hx (dyad_pos _) (by
        rw [dyad_succ]
        linarith [dyad_pos k])
    · rw [step_zero _ ((div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) (dyad_pos _).le).trans zero_le_one),
        step_zero _ ((div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) (dyad_pos _).le).trans zero_le_one), sub_self]

private theorem angularBand_sum (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n+1), angularBand k x = step (x / dyad n) := by
  induction n with
  | zero => simp [angularBand, dyad]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    change step (x / dyad n) + (step (x / dyad (n+1)) - step (x / dyad n)) = _
    abel

private theorem angularBand_hasSum (x : ℝ) (hx : 0 < x) : HasSum (fun k => angularBand k x) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => angularBand_nonneg k x)]
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 4⁻¹) (by norm_num : (4⁻¹ : ℝ) < 1)
  have hcut : ∀ᶠ n : ℕ in atTop, dyad n < x / 2 :=
    h.eventually_lt_const (half_pos hx)
  have he : ∀ᶠ n : ℕ in atTop, (∑ k ∈ Finset.range (n+1), angularBand k x) = 1 := by
    filter_upwards [hcut] with n hn
    rw [angularBand_sum, step_one _ ((le_div_iff₀ (dyad_pos n)).mpr (by linarith))]
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  exact tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)

/-- The same angular partition can be used on the original and other
marked blocks, with positive widths prescribed before forming the sums. -/
def canonicalActiveBands : Data where
  angular := angularBand
  smooth := by
    intro k n
    cases k with
    | zero => exact step_smooth n
    | succ k => exact ((step_smooth n).comp (by fun_prop : ContDiff ℝ n
        (fun x : ℝ => x / dyad (k+1)))).sub ((step_smooth n).comp (by fun_prop))
  nonneg := angularBand_nonneg
  sum_one := angularBand_hasSum
  support := by
    refine ⟨1, 8, by norm_num, by norm_num, ?_⟩
    intro k x h
    cases k with
    | zero =>
      refine ⟨?_, Or.inl rfl⟩
      by_contra! hx
      exact h (step_zero x (by simpa [dyad] using hx.le))
    | succ k =>
      simp only [one_mul]
      have hl : dyad (k+1) ≤ x := by
        by_contra! hx
        have h' : x ≤ dyad k := hx.le.trans (by rw [dyad_succ]; linarith [dyad_pos k])
        apply h
        change step (x / dyad (k+1)) - step (x / dyad k) = 0
        rw [step_zero _ ((div_le_one (dyad_pos _)).mpr hx.le),
          step_zero _ ((div_le_one (dyad_pos _)).mpr h'), sub_self]
      refine ⟨hl, Or.inr ?_⟩
      rw [dyad_succ]
      by_contra! hx
      have h₂ : 2 * dyad k ≤ x := by linarith
      have h₁ : 2 * dyad (k+1) ≤ x := by rw [dyad_succ]; linarith [dyad_pos k]
      apply h
      change step (x / dyad (k+1)) - step (x / dyad k) = 0
      rw [step_one _ ((le_div_iff₀ (dyad_pos _)).mpr h₁),
        step_one _ ((le_div_iff₀ (dyad_pos _)).mpr h₂), sub_self]
  originalWidth := dyad
  widths := ⟨1, 1, by norm_num, le_rfl, fun k => by
    simp only [one_mul, le_refl, true_and, dyad]
    exact pow_le_one₀ (by norm_num) (by norm_num)⟩

end QG.Scalar.Scattering
