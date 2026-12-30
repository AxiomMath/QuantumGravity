import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCosineLaw
import QG.Scalar.Scattering.Collision.Angular.SubleadingReplacement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The normalized one-angle law and the mean and absolute integral of the regularized scalar row. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel
open private poleCosine poleCosine_measurable cosineDensity poleCosine_push
  from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCosineLaw

private theorem subleadingAngle_measurable (a : Angle) : Measurable (subleadingAngle a) := by
  unfold subleadingAngle
  fun_prop

/-- The transfer coordinate has constant density on the open unit interval. -/
theorem subleadingAngle_map (a : Angle) :
    Measure.map (subleadingAngle a) phaseTwo =
      ENNReal.ofReal (1 / (8 * Real.pi)) • volume.restrict (Ioo (0 : ℝ) 1) := by
  let φ (t : ℝ) := 1/2 + (-1/2)*t
  have hScale : (-1/2 : ℝ) ≠ 0 := by norm_num
  have hφ : MeasurableEmbedding φ :=
    (measurableEmbedding_addLeft (1/2 : ℝ)).comp (measurableEmbedding_mulLeft₀ hScale)
  have hPre : φ ⁻¹' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext t
    change (0 < φ t ∧ φ t < 1) ↔ (-1 < t ∧ t < 1)
    dsimp only [φ]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hMap : Measure.map φ volume = ENNReal.ofReal 2 • (volume : Measure ℝ) := by
    change Measure.map ((fun x : ℝ => 1/2+x) ∘ (fun x : ℝ => (-1/2)*x)) volume = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left hScale,
      Measure.map_smul _ (by fun_prop), Measure.IsAddLeftInvariant.map_add_left_eq_self]
    norm_num
  have hMapOn : Measure.map φ (volume.restrict (Ioo (-1 : ℝ) 1)) =
      ENNReal.ofReal 2 • (volume : Measure ℝ).restrict (Ioo 0 1) := by
    rw [← hPre, ← hφ.restrict_map, hMap, Measure.restrict_smul]
  have hComp : subleadingAngle a = φ ∘ poleCosine a := by
    funext t
    simp only [subleadingAngle, Function.comp_apply, φ, poleCosine]
    ring
  rw [hComp, ← Measure.map_map hφ.measurable (poleCosine_measurable a), poleCosine_push,
    cosineDensity, Measure.map_smul _ hφ.measurable.aemeasurable, hMapOn, smul_smul,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp [Real.pi_ne_zero]
  ring

theorem subleadingAngle_integral (a : Angle) {f : ℝ → ℝ} (hf : Measurable f) :
    8*Real.pi*(∫ l, f (subleadingAngle a l) ∂phaseTwo) = ∫ r in (0 : ℝ)..1, f r := by
  have h := integral_map (μ := phaseTwo) (subleadingAngle_measurable a).aemeasurable
    (f := f) hf.aestronglyMeasurable
  rw [subleadingAngle_map, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(8*Real.pi)), smul_eq_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one] at h
  rw [← h, ← mul_assoc, one_div, mul_inv_cancel₀ (by positivity : 8*Real.pi ≠ 0), one_mul]

theorem subleadingAngle_integrable_iff (a : Angle) {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun l => f (subleadingAngle a l)) phaseTwo ↔
      IntervalIntegrable f volume (0 : ℝ) 1 := by
  change Integrable (f ∘ subleadingAngle a) phaseTwo ↔ _
  rw [← integrable_map_measure hf.aestronglyMeasurable (subleadingAngle_measurable a).aemeasurable,
    subleadingAngle_map, integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
      ENNReal.ofReal_ne_top]
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).symm

private theorem subleadingRow_poles_intervalIntegrable {ε : ℝ} (hε : 0 < ε) :
    IntervalIntegrable (fun r : ℝ => (r+ε)⁻¹) volume (0 : ℝ) 1 ∧
    IntervalIntegrable (fun r : ℝ => (1-r+ε)⁻¹) volume (0 : ℝ) 1 := by
  constructor
  · apply ContinuousOn.intervalIntegrable
    refine (Continuous.continuousOn (by fun_prop)).inv₀ ?_
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    exact (add_pos_of_nonneg_of_pos hr.1 hε).ne'
  · apply ContinuousOn.intervalIntegrable
    refine (Continuous.continuousOn (by fun_prop)).inv₀ ?_
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    exact (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hr.2) hε).ne'

theorem subleadingRow_intervalIntegrable {ε : ℝ} (hε : 0 < ε) :
    let F (r : ℝ) := (r+ε)⁻¹+(1-r+ε)⁻¹+(r*(1-r)-2)
    IntervalIntegrable F volume (0 : ℝ) 1 := by
  intro F
  obtain ⟨h₁, h₂⟩ := subleadingRow_poles_intervalIntegrable hε
  have h₃ : Continuous (fun r : ℝ => r*(1-r)-2) := by fun_prop
  exact (h₁.add h₂).add (h₃.intervalIntegrable _ _)

private theorem subleadingRow_pole_pair {ε : ℝ} (hε : 0 < ε) :
    (∫ r in (0 : ℝ)..1, (r+ε)⁻¹+(1-r+ε)⁻¹) = 2*Real.log ((1+ε)/ε) := by
  obtain ⟨h₁, h₂⟩ := subleadingRow_poles_intervalIntegrable hε
  have hShift : (∫ r in (0 : ℝ)..1, (r+ε)⁻¹) = Real.log ((1+ε)/ε) := by
    rw [intervalIntegral.integral_comp_add_right (fun r : ℝ => r⁻¹) ε,
      zero_add, integral_inv_of_pos hε (by positivity)]
  have hReflect : (∫ r in (0 : ℝ)..1, (1-r+ε)⁻¹) = ∫ r in (0 : ℝ)..1, (r+ε)⁻¹ := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) (fun r : ℝ => (r+ε)⁻¹) 1)
  rw [intervalIntegral.integral_add h₁ h₂, hReflect, hShift]
  ring

theorem subleadingRow_pole_integral {ε : ℝ} (hε : 0 < ε) :
    let F (r : ℝ) := (r+ε)⁻¹+(1-r+ε)⁻¹+(r*(1-r)-2)
    (∫ r in (0 : ℝ)..1, F r - (r*(1-r)-2)) = 2*Real.log ((1+ε)/ε) := by
  intro F
  simpa only [F, add_sub_cancel_right] using subleadingRow_pole_pair hε

private theorem subleadingRow_abs_mean {ε : ℝ} (hε : 0 < ε) :
    let F (r : ℝ) := (r+ε)⁻¹+(1-r+ε)⁻¹+(r*(1-r)-2)
    (∫ r in (0 : ℝ)..1, |F r|) ≤ 2 * Real.log ((1+ε)/ε) + 2 := by
  intro F
  obtain ⟨h₁, h₂⟩ := subleadingRow_poles_intervalIntegrable hε
  have hConst : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume (0 : ℝ) 1 :=
    continuous_const.intervalIntegrable _ _
  have hMajor : IntervalIntegrable (fun r : ℝ => (r+ε)⁻¹+(1-r+ε)⁻¹+2) volume (0 : ℝ) 1 :=
    (h₁.add h₂).add hConst
  calc
    _ ≤ ∫ r in (0 : ℝ)..1, (r+ε)⁻¹+(1-r+ε)⁻¹+2 := by
      apply intervalIntegral.integral_mono_on zero_le_one (subleadingRow_intervalIntegrable hε).abs hMajor
      intro r hr
      have hPos₁ : 0 ≤ (r+ε)⁻¹ := inv_nonneg.mpr (add_nonneg hr.1 hε.le)
      have hPos₂ : 0 ≤ (1-r+ε)⁻¹ := inv_nonneg.mpr (add_nonneg (sub_nonneg.mpr hr.2) hε.le)
      have hD₀ : 0 ≤ r*(1-r) := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
      have hD₁ : r*(1-r) ≤ 1 := (mul_le_of_le_one_right hr.1 (sub_le_self _ hr.1)).trans hr.2
      calc
        |F r| ≤ |(r+ε)⁻¹+(1-r+ε)⁻¹| + |r*(1-r)-2| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_of_nonneg (add_nonneg hPos₁ hPos₂), abs_of_nonpos (by linarith : r*(1-r)-2 ≤ 0)]
          linarith
    _ = _ := by
      rw [intervalIntegral.integral_add (h₁.add h₂) hConst, subleadingRow_pole_pair hε,
        intervalIntegral.integral_const]
      norm_num

/-- The absolute mean of the regularized row grows at most logarithmically,
and hence satisfies the sixth-power price used by the replacement estimates. -/
theorem subleadingRow_l1 :
    let F (ε r : ℝ) := (r+ε)⁻¹+(1-r+ε)⁻¹+(r*(1-r)-2)
    ∃ C ≥ (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a : Angle,
      8*Real.pi*(∫ l, |F (t^8) (subleadingAngle a l)| ∂phaseTwo) ≤ C*(1+|Real.log t|)^6 := by
  intro F
  refine ⟨16, by norm_num, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  intro a
  have ht₈ : 0 < t^8 := pow_pos ht.1 8
  have ht₈le : t^8 ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
  have hMeas : Measurable (fun r => |F (t^8) r|) := by
    unfold F
    fun_prop
  rw [show 8*Real.pi*(∫ l, |F (t^8) (subleadingAngle a l)| ∂phaseTwo) =
    ∫ r in (0 : ℝ)..1, |F (t^8) r| from subleadingAngle_integral a hMeas]
  calc
    _ ≤ 2 * Real.log ((1+t^8)/t^8) + 2 := subleadingRow_abs_mean ht₈
    _ ≤ 16*(1+|Real.log t|) := by
      rw [Real.log_div (by positivity) ht₈.ne', Real.log_pow]
      norm_num
      have hLog := Real.log_le_sub_one_of_pos (show 0 < 1+t^8 by positivity)
      linarith [neg_le_abs (Real.log t)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_self_pow₀ (by linarith [abs_nonneg (Real.log t)]) (by decide)) (by norm_num)

private theorem subleadingRow_reciprocal_approx {t x : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hx : t^2 ≤ x) : |(x+t^8)⁻¹-x⁻¹| ≤ t := by
  have hx₀ : 0 < x := (pow_pos ht 2).trans_le hx
  have he : 0 < t^8 := pow_pos ht 8
  have hDen : 0 < x*(x+t^8) := mul_pos hx₀ (add_pos hx₀ he)
  have hEq : (x+t^8)⁻¹-x⁻¹ = -(t^8 / (x*(x+t^8))) := by
    field_simp [hx₀.ne', (add_pos hx₀ he).ne']
    ring
  rw [hEq, abs_neg, abs_of_nonneg (div_nonneg he.le hDen.le)]
  apply (div_le_iff₀ hDen).mpr
  calc
    t^8 ≤ t^5 := pow_le_pow_of_le_one ht.le ht₁ (by decide)
    _ = t*(t^2*t^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hx (hx.trans (le_add_of_nonneg_right he.le)) (by positivity) hx₀.le) ht.le

theorem subleadingRow_approx {t r : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) (hAway : t^2 ≤ r*(1-r)) :
    let F (ε r : ℝ) := (r+ε)⁻¹+(1-r+ε)⁻¹+(r*(1-r)-2)
    |F (t^8) r - ((r*(1-r))⁻¹-2+r*(1-r))| ≤ 2*t := by
  intro F
  have hr₁ : 0 < 1-r := sub_pos.mpr hr.2
  have hLeft : t^2 ≤ r := hAway.trans (mul_le_of_le_one_right hr.1.le (sub_le_self _ hr.1.le))
  have hRight : t^2 ≤ 1-r := hAway.trans (mul_le_of_le_one_left hr₁.le hr.2.le)
  have hPole : (r*(1-r))⁻¹ = r⁻¹+(1-r)⁻¹ := by
    field_simp [hr.1.ne', hr₁.ne']
    ring
  have hEq : F (t^8) r - ((r*(1-r))⁻¹-2+r*(1-r)) =
      ((r+t^8)⁻¹-r⁻¹) + ((1-r+t^8)⁻¹-(1-r)⁻¹) := by
    rw [hPole]
    unfold F
    ring
  rw [hEq]
  exact (abs_add_le _ _).trans
    ((add_le_add (subleadingRow_reciprocal_approx ht ht₁ hLeft)
      (subleadingRow_reciprocal_approx ht ht₁ hRight)).trans_eq (by ring))

end QG.Scalar.Scattering
