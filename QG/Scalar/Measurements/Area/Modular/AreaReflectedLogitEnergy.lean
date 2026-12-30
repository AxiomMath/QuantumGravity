import QG.Scalar.Measurements.Area.Modular.AreaReflectedLogitSymplectic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Derivative energy of the reflected signed-line orbit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace QG.Scalar.Laboratory

private theorem areaReflectedLogitProfile_differentiableAt {a b r : ℝ} (hab : a < b)
    (hr : r ∈ Iio a ∪ Ioi b) {q : ℝ → ℝ} (hq : Differentiable ℝ q) :
    DifferentiableAt ℝ (areaReflectedLogitProfile a b q) r := by
  have hra : r ≠ a := by
    rcases hr with h | h
    · exact (show r < a from h).ne
    · exact (hab.trans (show b < r from h)).ne'
  have hrb : r ≠ b := by
    rcases hr with h | h
    · exact ((show r < a from h).trans hab).ne
    · exact (show b < r from h).ne'
  have hratio : DifferentiableAt ℝ (fun z : ℝ => (z-a)/(z-b)) r :=
    (differentiableAt_id.sub (differentiableAt_const a)).div
      (differentiableAt_id.sub (differentiableAt_const b)) (sub_ne_zero.mpr hrb)
  have hlog := hratio.log (div_ne_zero (sub_ne_zero.mpr hra) (sub_ne_zero.mpr hrb))
  have hc : DifferentiableAt ℝ (fun z : ℝ => q 0 - q (Real.log ((z-a)/(z-b)))) r :=
    (differentiableAt_const _).sub ((hq _).comp r hlog)
  have hn : areaReflectedLogitProfile a b q =ᶠ[𝓝 r]
      fun z => q 0 - q (Real.log ((z-a)/(z-b))) :=
    Filter.mem_of_superset ((isOpen_Iio.union isOpen_Ioi).mem_nhds hr) fun z hz => by
      change areaReflectedLogitProfile a b q z = q 0 - q (Real.log ((z-a)/(z-b)))
      simp only [areaReflectedLogitProfile, ite_eq_left hz]
  exact hc.congr_of_eventuallyEq hn

private theorem areaLogit_exterior_den_ne {t : ℝ} (ht : t ≠ 0) :
    1 + (-1) * Real.exp t ≠ 0 := by
  intro he
  apply ht (Real.exp_injective _)
  rw [Real.exp_zero]
  linarith

private theorem areaLogit_exterior_jac_ne {a b t : ℝ} (hab : a < b) (ht : t ≠ 0) :
    areaLogitJacobian a b (-1) t ≠ 0 := by
  unfold areaLogitJacobian
  exact div_ne_zero
    (mul_ne_zero (sub_pos.mpr hab).ne' (mul_ne_zero (by norm_num) (Real.exp_pos t).ne'))
    (pow_ne_zero _ (areaLogit_exterior_den_ne ht))

/-- The negative reflected profile has the exact derivative after the
orientation reversal of the exterior chart. -/
theorem areaReflectedLogitProfile_pullback_deriv {a b : ℝ} (hab : a < b)
    {q : ℝ → ℝ} (hq : Differentiable ℝ q) {t : ℝ} (ht : t ≠ 0) :
    deriv (areaReflectedLogitProfile a b q) (areaLogitRadius a b (-1) t) *
      areaLogitJacobian a b (-1) t = -deriv q t := by
  have hf := areaReflectedLogitProfile_differentiableAt hab
    (areaLogitRadius_mem_exterior hab ht) hq
  have hR := areaLogitRadius_deriv a b (-1) t (areaLogit_exterior_den_ne ht)
  have hF := hf.hasDerivAt.comp t hR
  have hEq : (areaReflectedLogitProfile a b q ∘ areaLogitRadius a b (-1)) =ᶠ[𝓝 t]
      fun z => q 0 - q z :=
    Filter.mem_of_superset (isOpen_compl_singleton.mem_nhds (show t ∈ ({0} : Set ℝ)ᶜ from ht))
      fun z hz => areaReflectedLogitProfile_pullback hab q (by simpa using hz)
  have hq' := (hasDerivAt_const t (q 0)).sub (hq t).hasDerivAt
  have hd : deriv (fun z => q 0 - q z) t = -deriv q t := by
    change deriv ((fun _ => q 0) - q) t = _
    simpa only [zero_sub] using hq'.deriv
  exact hF.deriv.symm.trans (hEq.deriv_eq.trans hd)

/-- Exact Lebesgue change of variables for the exterior derivative square.
The apparent singularity at projective infinity is handled by the omitted
null point in the log coordinate. -/
theorem areaReflectedLogitProfile_exterior_energy {a b : ℝ} (hab : a < b)
    {q : ℝ → ℝ} (hq : Differentiable ℝ q) :
    (∫⁻ r in Iio a ∪ Ioi b, ENNReal.ofReal (deriv (areaReflectedLogitProfile a b q) r ^ 2)) =
      ∫⁻ t in ({0} : Set ℝ)ᶜ,
        ENNReal.ofReal ((deriv q t)^2 * |areaLogitJacobian a b (-1) t|⁻¹) := by
  rw [← areaLogitRadius_exterior_image hab]
  have hm : MeasurableSet (({0} : Set ℝ)ᶜ) := (measurableSet_singleton 0).compl
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hm
    (fun t ht => (areaLogitRadius_deriv a b (-1) t
      (areaLogit_exterior_den_ne (by simpa using ht))).hasDerivWithinAt)
    (areaLogitRadius_exterior_injOn hab)]
  refine lintegral_congr_ae ((ae_restrict_mem hm).mono fun t ht => ?_)
  have ht' : t ≠ 0 := by simpa using ht
  have hJ := areaLogit_exterior_jac_ne hab ht'
  have hcomp := areaReflectedLogitProfile_pullback_deriv hab hq ht'
  change ENNReal.ofReal |areaLogitJacobian a b (-1) t| *
      ENNReal.ofReal (deriv (areaReflectedLogitProfile a b q) (areaLogitRadius a b (-1) t) ^ 2) =
      ENNReal.ofReal (deriv q t ^ 2 * |areaLogitJacobian a b (-1) t|⁻¹)
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← neg_sq (deriv q t), ← hcomp, mul_pow,
    ← sq_abs (areaLogitJacobian a b (-1) t)]
  congr 1
  field_simp [abs_ne_zero.mpr hJ]

/-- On a log-coordinate support of radius `T`, the energy costs at most
`2 exp(T)/(b-a)` times the ordinary line derivative square. -/
theorem areaReflectedLogitProfile_exterior_energy_le {a b : ℝ} (hab : a < b)
    {q : ℝ → ℝ} (hq : Differentiable ℝ q) (T : ℝ)
    (hSupp : ∀ t, T < |t| → deriv q t = 0) :
    (∫⁻ r in Iio a ∪ Ioi b, ENNReal.ofReal (deriv (areaReflectedLogitProfile a b q) r ^ 2)) ≤
      ENNReal.ofReal (2 * Real.exp T/(b-a)) * ∫⁻ t, ENNReal.ofReal (deriv q t ^ 2) := by
  rw [areaReflectedLogitProfile_exterior_energy hab hq]
  let f := fun t => ENNReal.ofReal (deriv q t ^ 2)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ∫⁻ t in ({0} : Set ℝ)ᶜ, ENNReal.ofReal (2 * Real.exp T/(b-a)) * f t := by
      refine lintegral_mono_ae
        ((ae_restrict_mem ((measurableSet_singleton (0 : ℝ)).compl)).mono fun t ht => ?_)
      change ENNReal.ofReal (deriv q t ^ 2 * |areaLogitJacobian a b (-1) t|⁻¹) ≤
        ENNReal.ofReal (2 * Real.exp T/(b-a)) * ENNReal.ofReal (deriv q t ^ 2)
      rw [mul_comm (ENNReal.ofReal (2 * Real.exp T/(b-a))), ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hs : T < |t|
      · simp [hSupp t hs]
      · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        refine (areaLogit_exterior_invJacobian_le hab (by simpa using ht)).trans ?_
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_not_gt hs)) (by norm_num))
          (sub_nonneg.mpr hab.le)
    _ ≤ _ := setLIntegral_le_lintegral _ _

private theorem areaReflectedLogitProfile_energy_eq_exterior {a b : ℝ} (q : ℝ → ℝ) :
    (∫⁻ r, ENNReal.ofReal (deriv (areaReflectedLogitProfile a b q) r ^ 2)) =
      ∫⁻ r in Iio a ∪ Ioi b, ENNReal.ofReal (deriv (areaReflectedLogitProfile a b q) r ^ 2) := by
  let f := fun r => ENNReal.ofReal (deriv (areaReflectedLogitProfile a b q) r ^ 2)
  change (∫⁻ r, f r) = ∫⁻ r in Iio a ∪ Ioi b, f r
  rw [← lintegral_indicator (measurableSet_Iio.union measurableSet_Ioi) f]
  refine lintegral_congr_ae ?_
  filter_upwards [volume.ae_ne a, volume.ae_ne b] with r hra hrb
  by_cases h : r ∈ Iio a ∪ Ioi b
  · exact (indicator_of_mem h f).symm
  · rw [indicator_of_notMem h]
    have hr : r ∈ Ioo a b := by
      have ha : ¬r < a := fun k => h (Or.inl k)
      have hb : ¬b < r := fun k => h (Or.inr k)
      exact ⟨lt_of_le_of_ne (le_of_not_gt ha) hra.symm, lt_of_le_of_ne (le_of_not_gt hb) hrb⟩
    simp [f, areaReflectedLogitProfile_deriv_zero hr]

/-- Translation by `τ` in the logit variable increases the signed-line
derivative cost by at most `exp |τ|` over the compact support bound. -/
theorem areaReflectedLogitProfile_shift_energy {a b : ℝ} (hab : a < b)
    {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) (R τ : ℝ)
    (hSupp : ∀ t, R < |t| → deriv q t = 0) :
    (∫⁻ r, ENNReal.ofReal (deriv (areaReflectedLogitProfile a b (fun t => q (t+τ))) r ^ 2)) ≤
      ENNReal.ofReal (2 * Real.exp (R+|τ|)/(b-a)) * ∫⁻ t, ENNReal.ofReal (deriv q t ^ 2) := by
  let p := fun t => q (t+τ)
  have hd := hq.differentiable (by simp)
  have hp : Differentiable ℝ p := hd.comp (differentiable_id.add_const _)
  have hp' (t : ℝ) : deriv p t = deriv q (t+τ) := by
    have h := ((hd (t+τ)).hasDerivAt.comp t ((hasDerivAt_id' t).add_const τ)).deriv
    simpa only [p, Function.comp_def, mul_one] using h
  have hSupp' (t : ℝ) (ht : R+|τ| < |t|) : deriv p t = 0 := by
    rw [hp']
    apply hSupp
    have h := abs_sub (t+τ) τ
    rw [add_sub_cancel_right] at h
    linarith
  have hInv :
      (∫⁻ t, ENNReal.ofReal (deriv p t ^ 2)) = ∫⁻ t, ENNReal.ofReal (deriv q t ^ 2) := by
    simp_rw [hp']
    exact (measurePreserving_add_right (volume : Measure ℝ) τ).lintegral_comp
      (((hq.continuous_deriv (by simp)).measurable.pow_const 2).ennreal_ofReal)
  change (∫⁻ r, ENNReal.ofReal (deriv (areaReflectedLogitProfile a b p) r ^ 2)) ≤ _
  rw [areaReflectedLogitProfile_energy_eq_exterior p, ← hInv]
  exact areaReflectedLogitProfile_exterior_energy_le hab hp _ hSupp'

end QG.Scalar.Laboratory
