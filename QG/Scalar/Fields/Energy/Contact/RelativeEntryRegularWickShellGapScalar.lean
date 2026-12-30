import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.Normed.Group.Bounded

/-! The smooth step divided by the signed energy gap. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

/-- The smooth step used both for the energy gap and the lower leg cut.
Its transitions are on the fixed unit interval [1,2]. -/
structure WickShellRamp where
  μ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ μ
  zero : ∀ t ≤ 1, μ t = 0
  one : ∀ t ≥ 2, μ t = 1

/-- The signed cutoff reciprocal. Lean's division at zero is the
constant-zero continuation selected by the open zero neighborhood. -/
def relativeEntry_wickShellGapProfile (R : WickShellRamp) (t : ℝ) : ℝ := R.μ t / t

theorem relativeEntry_wickShell_gapProfile_zero (R : WickShellRamp) {t : ℝ} (ht : t ≤ 1) :
    relativeEntry_wickShellGapProfile R t = 0 := by
  simp [relativeEntry_wickShellGapProfile, R.zero t ht]

theorem relativeEntry_wickShell_gapProfile_smooth (R : WickShellRamp) :
    ContDiff ℝ ∞ (relativeEntry_wickShellGapProfile R) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact relativeEntry_wickShell_gapProfile_zero R (mem_Iio.mp hx).le
  · exact R.smooth.contDiffAt.div contDiffAt_id ht

theorem relativeEntry_wickShell_gapProfile_flat (R : WickShellRamp) (m : ℕ) {t : ℝ} (ht : t < 1) :
    iteratedDeriv m (relativeEntry_wickShellGapProfile R) t = 0 := by
  have h : relativeEntry_wickShellGapProfile R =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact relativeEntry_wickShell_gapProfile_zero R (mem_Iio.mp hx).le
  rw [h.iteratedDeriv_eq m]
  exact iteratedDeriv_const_zero

private theorem wickShell_gapProfile_high (R : WickShellRamp) (m : ℕ) {t : ℝ} (ht : 2 < t) :
    ‖iteratedDeriv m (relativeEntry_wickShellGapProfile R) t‖ ≤ m.factorial := by
  have h : relativeEntry_wickShellGapProfile R =ᶠ[𝓝 t] (fun x => 1 / x) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    simp [relativeEntry_wickShellGapProfile, R.one x (mem_Ioi.mp hx).le]
  rw [h.iteratedDeriv_eq m]
  have hh := iteratedDerivWithin_one_div m (s := (univ : Set ℝ)) isOpen_univ (mem_univ t)
  rw [iteratedDerivWithin_univ] at hh
  rw [hh, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (by positivity)]
  have ht₀ : 0 < t := by linarith
  have htPow : ‖t ^ (-1 - m : ℤ)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (zpow_nonneg ht₀.le _)]
    exact zpow_le_one_of_nonpos₀ (by linarith) (by omega)
  exact mul_le_of_le_one_right (by positivity) htPow

/-- All fixed derivatives of the quotient profile have bounds independent
of the shell. Above the transition the factorial bound is that of 1/t. -/
theorem relativeEntry_wickShell_gapProfile_bounds (R : WickShellRamp) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ N, ∀ t, ‖iteratedDeriv m (relativeEntry_wickShellGapProfile R) t‖ ≤ C := by
  have hCompact (m : ℕ) : ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 2,
      ‖iteratedDeriv m (relativeEntry_wickShellGapProfile R) t‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn
      ((relativeEntry_wickShell_gapProfile_smooth R).continuous_iteratedDeriv m (by simp)).continuousOn
  choose C hC using hCompact
  refine ⟨(∑ j ∈ Finset.range (N+1), (|C j| + j.factorial)), by positivity, ?_⟩
  intro m hm t
  have hSum : |C m| + (m.factorial : ℝ) ≤
      ∑ j ∈ Finset.range (N+1), (|C j| + j.factorial) :=
    Finset.single_le_sum (f := fun j : ℕ => |C j| + (j.factorial : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
  refine le_trans ?_ hSum
  by_cases ht : t < 0
  · rw [relativeEntry_wickShell_gapProfile_flat R m (lt_trans ht (by norm_num)), norm_zero]
    positivity
  · by_cases ht' : t ≤ 2
    · exact (hC m t ⟨le_of_not_gt ht, ht'⟩).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
    · exact (wickShell_gapProfile_high R m (lt_of_not_ge ht')).trans
        (le_add_of_nonneg_left (abs_nonneg _))

/-- Insert the fixed profile at signed energy difference `Δ`, with
threshold scale `ℏ v / ℓ`. The numerator is ℏ as in the shell symbol. -/
def relativeEntry_wickShellScaledGap (R : WickShellRamp) (h ℓ v Δ : ℝ) : ℝ :=
  (h / Δ) * R.μ (ℓ * Δ / (h * v))

theorem relativeEntry_wickShell_scaledGap_profile (R : WickShellRamp)
    {h ℓ v : ℝ} (hh : 0 < h) (hℓ : 0 < ℓ) (hv : 0 < v) (Δ : ℝ) :
    relativeEntry_wickShellScaledGap R h ℓ v Δ =
      (ℓ / v) * relativeEntry_wickShellGapProfile R ((ℓ / (h * v)) * Δ) := by
  by_cases hΔ : Δ = 0
  · subst Δ
    simp [relativeEntry_wickShellScaledGap, relativeEntry_wickShellGapProfile]
  have ha : ℓ * Δ / (h * v) = (ℓ / (h * v)) * Δ := by ring
  unfold relativeEntry_wickShellScaledGap relativeEntry_wickShellGapProfile
  rw [ha]
  field_simp

theorem relativeEntry_wickShell_scaledGap_derivative (R : WickShellRamp)
    {h ℓ v : ℝ} (hh : 0 < h) (hℓ : 0 < ℓ) (hv : 0 < v) (m : ℕ) (Δ : ℝ) :
    iteratedDeriv m (relativeEntry_wickShellScaledGap R h ℓ v) Δ =
      (ℓ / v) * (ℓ / (h * v))^m *
        iteratedDeriv m (relativeEntry_wickShellGapProfile R) ((ℓ / (h * v)) * Δ) := by
  have h := funext (relativeEntry_wickShell_scaledGap_profile R hh hℓ hv)
  rw [h, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul ((relativeEntry_wickShell_gapProfile_smooth R).of_le (by simp)),
    mul_assoc]

/-- The globally smooth cutoff reciprocal is flat throughout the rejected
neighborhood of signed gap zero, including all negative gaps. -/
theorem relativeEntry_wickShell_scaledGap_flat (R : WickShellRamp)
    {h ℓ v : ℝ} (hh : 0 < h) (hℓ : 0 < ℓ) (hv : 0 < v) (m : ℕ) {Δ : ℝ}
    (hΔ : Δ < h*v/ℓ) :
    iteratedDeriv m (relativeEntry_wickShellScaledGap R h ℓ v) Δ = 0 := by
  rw [relativeEntry_wickShell_scaledGap_derivative R hh hℓ hv]
  rw [relativeEntry_wickShell_gapProfile_flat R m]
  · simp
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos hh hv), one_mul]
    simpa only [mul_comm ℓ Δ] using (lt_div_iff₀ hℓ).mp hΔ

/-- With `h,v` fixed, one signed-gap derivative costs another
`ℓ/(h v)`, in addition to the factor `ℓ/v` from the denominator. -/
theorem relativeEntry_wickShell_scaledGap_bounds (R : WickShellRamp) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h ℓ v : ℝ}, 0 < h → 0 < ℓ → 0 < v →
      ∀ m ≤ N, ∀ Δ, ‖iteratedDeriv m (relativeEntry_wickShellScaledGap R h ℓ v) Δ‖ ≤
        (ℓ / v) * (ℓ / (h * v))^m * C := by
  obtain ⟨C, hC, hBound⟩ := relativeEntry_wickShell_gapProfile_bounds R N
  refine ⟨C, hC, ?_⟩
  intro h ℓ v hh hℓ hv m hm Δ
  rw [relativeEntry_wickShell_scaledGap_derivative R hh hℓ hv, norm_mul,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hBound m hm _) (by positivity)

end QG.Scalar.Fields
