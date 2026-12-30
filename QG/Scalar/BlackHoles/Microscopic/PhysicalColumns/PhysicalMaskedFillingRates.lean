import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLocalizedFillingPrice
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalMaskedFillingCutGraph

/-! Rates for the physical pure filling test and the total-cut Fourier tail. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped Classical ENNReal Topology SchwartzMap

namespace QG.Scalar.Microscopic.PhysicalMaskedFillingRates

open PhysicalMaskedFillingCutGraph (length_pos)
open PhysicalFillingExterior (exteriorMass positionCoefficient exteriorShell test_exteriorMass)
open PhysicalFillingRestored (integrable_of_energy)
open PhysicalFillingGeometry (scale)
open PhysicalLocalizedFillingPrice
open PhysicalFillingCentreCut (kernel)
open QG.Canonical.BodyPlacement (nearestScale)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open private nearestScale_div_tendsto from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateEquatorNativeLower

variable {c : Constants} (x : Realized c) {radius : Radius} (p : Body.Calibration radius)

/-- The pure filling exterior rate at any fixed physical collar containing
its contracted chart exterior radius. -/
theorem eventually_pure_test {τ rate count ext radius₀ : ℝ} {bound : ℕ → ℝ}
    (hext : 0 < ext) (hRadius : ext < radius₀) (N : ℕ) :
    ∀ᶠ m : ℝ in atTop, ∀ W : FillingShell x p m τ rate count ext bound, ∀ u : W.coefficients,
      ‖test x (length_pos x) (radius₀*m) W.degree (W.install u)‖ ≤ m ^ (-(N:ℝ)) * ‖u‖ := by
  let a := radius₀ / ext
  have ha : 1 < a := (lt_div_iff₀ hext).mpr (by simpa only [one_mul] using hRadius)
  let j := N+1
  filter_upwards [nearestScale_div_tendsto.eventually_lt_const ha,
    eventually_ge_atTop (max 1 (bound j))] with m hNear hm W u
  have hm₁ : 1 ≤ m := (le_max_left _ _).trans hm
  have hm₀ : 0 < m := zero_lt_one.trans_le hm₁
  have hBound : bound j ≤ m := (le_max_right _ _).trans hm
  have hc := length_pos x
  have hInt (s : Spins W.degree) : Integrable (fun k => x.F.wave W.degree (W.install u) k s) :=
    integrable_of_energy x ((W.support u W.degree).mono fun _ hk i hi =>
      show Body.energy c _ ≤ PhysicalLargeFilling.target p m + windowWidth m τ by
        linarith [lt_of_abs_lt (hk i hi).2.2.1]) s
  have hMargin : W.chartLength * ext / c.length ≤ radius₀*m := calc
    _ ≤ nearestScale m * c.length * ext / c.length :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right W.chartLength_le hext.le) hc.le
    _ = nearestScale m * ext := by field_simp [hc.ne']
    _ ≤ (a*m) * ext :=
      mul_le_mul_of_nonneg_right ((div_lt_iff₀ hm₀).mp hNear).le hext.le
    _ = _ := by dsimp [a]; field_simp [hext.ne']
  have hMass : exteriorMass (radius₀*m) (positionCoefficient x W.degree (W.install u)) ≤
      exteriorMass (W.chartLength * ext / c.length) (positionCoefficient x W.degree (W.install u)) := by
    unfold exteriorMass
    exact Finset.sum_le_sum fun _ _ => lintegral_mono_set fun _ ⟨i, hi⟩ => ⟨i, hMargin.trans hi⟩
  have hL := test_exteriorMass x hc W.degree (radius₀*m) (W.install u) hInt
  rw [mul_comm c.length, mul_div_cancel_right₀ _ hc.ne'] at hL
  rw [← hL, ← test_exteriorMass x W.chartLength_pos W.degree ext (W.install u) hInt] at hMass
  have hTest := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hMass)
  refine hTest.trans ((W.exterior j u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  calc
    _ ≤ m / m^(2*j) := div_le_div_of_nonneg_right hBound (by positivity)
    _ = m ^ (1-((2*j : ℕ) : ℝ)) := by rw [Real.rpow_sub hm₀, Real.rpow_one, Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hm₁ (by dsimp [j]; push_cast; linarith)

/-- The quarter-plateau mask has a power-growing comoving radius. Its
Schwartz translation tail therefore pays every fixed physical power. -/
theorem eventually_mask_tail {τ ρ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) (hρ : 0 < ρ) (N : ℕ) :
    ∃ j : ℕ, ∀ᶠ m : ℝ in atTop, ∀ q : ℕ, 0 < q → scale q = nearestScale m →
      0 < momentumBudget q τ ∧
      (2 * Real.pi / (ρ * (m * momentumBudget q τ))) ^ j *
        (∫ z, ‖z‖ ^ j * ‖kernel z‖) ≤ m ^ (-(N:ℝ)) := by
  let e := τ/2
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨j, hj⟩ := exists_nat_ge (((N:ℝ)+1)/e)
  let C := (2 * Real.pi / ρ) ^ j * ∫ z, ‖z‖ ^ j * ‖kernel z‖
  have hTerm : 0 ≤ ∫ z, ‖z‖ ^ j * ‖kernel z‖ := integral_nonneg (fun _ => by positivity)
  refine ⟨j, ?_⟩
  filter_upwards [eventually_width_lt_budget hτ hτ', eventually_ge_atTop (max 1 C)]
    with m hB hm q hq hEq
  have hm₁ : 1 ≤ m := (le_max_left _ _).trans hm
  have hm₀ : 0 < m := zero_lt_one.trans_le hm₁
  have hB' := hB q hq hEq
  have hs : 0 < momentumBudget q τ := (Real.rpow_pos_of_pos hm₀ _).trans hB'
  have hGrow : m ^ e ≤ m * momentumBudget q τ := by
    calc
      _ = m * windowWidth m τ := by
        rw [windowWidth]
        nth_rw 2 [← Real.rpow_one m]
        rw [← Real.rpow_add hm₀]
        congr 1
        dsimp [e]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB'.le hm₀.le
  refine ⟨hs, ?_⟩
  calc
    _ ≤ (2 * Real.pi / (ρ * m^e))^j * (∫ z, ‖z‖ ^ j * ‖kernel z‖) := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hTerm
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hGrow hρ.le)
    _ = C * m^(-e*j:ℝ) := by
      rw [← div_div, div_pow, ← Real.rpow_mul_natCast hm₀.le, div_eq_mul_inv,
        ← Real.rpow_neg hm₀.le, neg_mul]
      dsimp [C]
      ring
    _ ≤ m * m^(-e*j:ℝ) := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hm) (by positivity)
    _ = m^(1-e*j:ℝ) := by
      nth_rw 1 [← Real.rpow_one m]
      rw [← Real.rpow_add hm₀]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hm₁ (by
      have hJ := (div_le_iff₀ he).mp hj
      linarith)

end QG.Scalar.Microscopic.PhysicalMaskedFillingRates
