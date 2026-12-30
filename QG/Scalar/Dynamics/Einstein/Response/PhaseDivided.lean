import QG.Scalar.Fields.Probes.Moments.ResponseClassical

/-! Divided remainders for a fitted real phase at zero strength. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- The quadratic coefficient of a fitted phase gives the canonical
divided response along signed strengths tending to zero. -/
theorem response_phase_divided {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (s : TestsAtMarks) (b q : ℕ → ℝ) :
    let P := classicalResponsePhase e s
    Tendsto b atTop (𝓝 0) →
    Tendsto q atTop (𝓝 (iteratedDeriv 2 P 0 / 2)) →
    (∀ᶠ n in atTop, b n ≠ 0) →
    Tendsto (fun n => ((b n)^2)⁻¹ •
      (cis (b n * deriv P 0 + (b n)^2 * q n) - 1 - b n • (Complex.I * (↑(deriv P 0) : ℂ))))
      atTop (𝓝 (iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2)) := by
  intro P hb hq hbne
  let a := deriv P 0
  let q₀ := iteratedDeriv 2 P 0 / 2
  let w (n : ℕ) : ℂ := Complex.I * ((a + b n * q n : ℝ) : ℂ)
  let z (n : ℕ) : ℂ := (b n : ℂ) * w n
  let E (n : ℕ) : ℂ := ((b n)^2)⁻¹ • (Complex.exp (z n) - (1 + z n + (z n)^2 / 2))
  have hInner : Tendsto (fun n => a + b n * q n) atTop (𝓝 a) := by
    simpa only [zero_mul, add_zero] using (tendsto_const_nhds (x := a)).add (hb.mul hq)
  have hw : Tendsto w atTop (𝓝 (Complex.I * (a : ℂ))) :=
    ((Complex.continuous_ofReal.tendsto a).comp hInner).const_mul Complex.I
  have hbC : Tendsto (fun n => (b n : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero, Function.comp_def] using (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hb
  have hz : Tendsto z atTop (𝓝 0) := by
    simpa only [z, zero_mul] using hbC.mul hw
  have hSmall : ∀ᶠ n in atTop, ‖z n‖ ≤ 1 :=
    hz.norm.eventually_le_const (by simp only [norm_zero, zero_lt_one])
  have hCost : Tendsto (fun n => ‖b n‖ * ‖w n‖ ^ 3) atTop (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using hb.norm.mul (hw.norm.pow 3)
  have hE : Tendsto E atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => ‖b n‖ * ‖w n‖ ^ 3) _ hCost
    filter_upwards [hSmall, hbne] with n hn hbn
    have hTaylor := Complex.exp_bound (n := 3) hn (by decide)
    norm_num [Finset.sum_range_succ] at hTaylor
    have hCubic : ‖Complex.exp (z n) - (1 + z n + (z n)^2 / 2)‖ ≤ ‖z n‖ ^ 3 := by
      exact hTaylor.trans (mul_le_of_le_one_right (by positivity) (by norm_num))
    have hNormZ : ‖z n‖ = ‖b n‖ * ‖w n‖ := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_real]
    change ‖((b n)^2)⁻¹ • (Complex.exp (z n) - (1 + z n + (z n)^2 / 2))‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    calc
      _ ≤ ((b n)^2)⁻¹ * ‖z n‖ ^ 3 :=
        mul_le_mul_of_nonneg_left hCubic (inv_nonneg.mpr (sq_nonneg _))
      _ = _ := by
        rw [hNormZ, mul_pow, ← mul_assoc, Real.norm_eq_abs,
          show |b n|^3 = (b n)^2 * |b n| by rw [pow_succ, sq_abs],
          ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hbn), one_mul]
  have hDecomp : (fun n => ((b n)^2)⁻¹ •
      (cis (b n * a + (b n)^2 * q n) - 1 - b n • (Complex.I * (a : ℂ)))) =ᶠ[atTop]
      fun n => E n + (Complex.I * (q n : ℂ) + (w n)^2 / 2) := by
    filter_upwards [hbne] with n hn
    have hPhase : cis (b n * a + (b n)^2 * q n) = Complex.exp (z n) := by
      unfold cis z w
      congr 1
      push_cast
      ring
    have hbc : (b n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [hPhase]
    simp only [E, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
    dsimp only [z, w]
    push_cast
    field_simp
    ring
  have hqTerm : Tendsto (fun n => Complex.I * (q n : ℂ)) atTop (𝓝 (Complex.I * (q₀ : ℂ))) :=
    ((Complex.continuous_ofReal.tendsto q₀).comp hq).const_mul Complex.I
  have hLimit := (hE.add (hqTerm.add ((hw.pow 2).div_const (2 : ℂ)))).congr' hDecomp.symm
  rw [zero_add] at hLimit
  have hCoeff := classicalResponse_quadratic_coefficient e s
  change iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2 =
    (Complex.I * (↑(iteratedDeriv 2 P 0) : ℂ) - (a : ℂ)^2) / 2 at hCoeff
  convert hLimit using 2
  rw [hCoeff, mul_pow, pow_two Complex.I, Complex.I_mul_I]
  dsimp only [q₀]
  push_cast
  ring

end QG.Scalar.Fields
