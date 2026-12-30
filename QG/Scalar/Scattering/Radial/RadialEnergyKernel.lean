import QG.Scalar.Scattering.Radial.RadialEnergyCommute
import QG.Scalar.Scattering.Radial.RadialProduct

/-! The nonsingular relative energy commutator kernel and its Schur bounds. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

/-- The kernel left by conjugating the radial transform by an energy power. -/
def radialEnergyCommuteKernel (ϑ : Cutoff) (width : Option ℝ) (v : Space3)
    (S a x y : ℝ) : ℝ :=
  kernel ϑ width x y * ((radialEnergy ϑ v S x / radialEnergy ϑ v S y) ^ a - 1)

theorem radialEnergyCommuteKernel_mul_power (ϑ : Cutoff) (width : Option ℝ) (v : Space3)
    {S : ℝ} (hS : 0 ≤ S) (a x y : ℝ) :
    radialEnergyCommuteKernel ϑ width v S a x y * radialEnergy ϑ v S y ^ a =
      radialEnergy ϑ v S x ^ a * kernel ϑ width x y -
        kernel ϑ width x y * radialEnergy ϑ v S y ^ a := by
  have hx := (radialEnergy_pos ϑ v hS x).le
  have hy := radialEnergy_pos ϑ v hS y
  have hya := (Real.rpow_pos_of_pos hy a).ne'
  unfold radialEnergyCommuteKernel
  rw [Real.div_rpow hx hy.le]
  field_simp

/-- Uniform bound on a single entry after cancellation of the diagonal pole. -/
def radialEnergyCommuteEntryBound (B a : ℝ) : ℝ := B * (Real.exp |a| * |a|) / Real.pi

/-- Exact fixed-width Schur constant and a common star-width bound. -/
def radialEnergyCommuteSchurBound (width : Option ℝ) (B a : ℝ) : ℝ :=
  2 * width.getD 1 * radialEnergyCommuteEntryBound B a

theorem radialEnergyCommuteEntryBound_nonneg {B : ℝ} (hB : 0 ≤ B) (a : ℝ) :
    0 ≤ radialEnergyCommuteEntryBound B a := by
  unfold radialEnergyCommuteEntryBound
  positivity

theorem radialEnergyCommuteSchurBound_nonneg {width : Option ℝ} (hw : WidthValid width)
    {B : ℝ} (hB : 0 ≤ B) (a : ℝ) : 0 ≤ radialEnergyCommuteSchurBound width B a := by
  have hwn : 0 ≤ width.getD 1 := by
    cases width with
    | none => norm_num
    | some w => exact hw.1.le
  unfold radialEnergyCommuteSchurBound
  exact mul_nonneg (mul_nonneg (by norm_num) hwn) (radialEnergyCommuteEntryBound_nonneg hB a)

private theorem kernel_zero_of_width_le (ϑ : Cutoff) {width : Option ℝ} (hw : WidthValid width)
    {x y : ℝ} (h : effectiveWidth width x y ≤ |x-y|) : kernel ϑ width x y = 0 := by
  have hp := (effectiveWidth_bounds hw x y).1
  have he : 1 ≤ |(x-y) / effectiveWidth width x y| := by
    rw [abs_div, abs_of_pos hp, le_div_iff₀ hp, one_mul]
    exact h
  have hv : ϑ.value ((x-y) / effectiveWidth width x y) = 0 := by
    by_contra hne
    exact (not_lt_of_ge he) (abs_lt.mpr (ϑ.support (subset_closure hne)))
  simp only [kernel, hv, zero_div]

theorem abs_radialEnergyCommuteKernel_le (ϑ : Cutoff) {width : Option ℝ} (hw : WidthValid width)
    {B : ℝ} (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B)
    (v : Space3) {S : ℝ} (hS : 0 ≤ S) (a x y : ℝ) :
    |radialEnergyCommuteKernel ϑ width v S a x y| ≤
      (Icc (x-1) (x+1)).indicator (fun _ => radialEnergyCommuteEntryBound B a) y := by
  by_cases hxy : |x-y| < 1
  · obtain ⟨h₁, h₂⟩ := abs_lt.mp hxy
    rw [indicator_of_mem (show y ∈ Icc (x-1) (x+1) from ⟨by linarith, by linarith⟩)]
    by_cases he : x = y
    · subst y
      simp only [radialEnergyCommuteKernel, kernel, sub_self, mul_zero, div_zero, zero_mul, abs_zero]
      exact radialEnergyCommuteEntryBound_nonneg hB _
    · have hb := abs_radialEnergy_pow_ratio_sub_le ϑ v hS a x y hxy.le
      have hz : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr he)
      rw [radialEnergyCommuteKernel, kernel, abs_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos]
      calc
        _ ≤ B / (Real.pi * |x-y|) * ((Real.exp |a| * |a|) * |x-y|) :=
          mul_le_mul (div_le_div_of_nonneg_right (hcut _) (by positivity)) hb (abs_nonneg _) (by positivity)
        _ = _ := by unfold radialEnergyCommuteEntryBound; field_simp
  · rw [radialEnergyCommuteKernel, kernel_zero_of_width_le ϑ hw
      ((effectiveWidth_bounds hw x y).2.trans (le_of_not_gt hxy)), zero_mul, abs_zero]
    exact indicator_nonneg (fun _ _ => radialEnergyCommuteEntryBound_nonneg hB _) _

private theorem lintegral_window_majorant {D : ℝ} (hD : 0 ≤ D) (x : ℝ) :
    (∫⁻ y : ℝ, ENNReal.ofReal ((Icc (x-1) (x+1)).indicator (fun _ => D) y)) =
      ENNReal.ofReal (2 * D) := by
  have he : (fun y => ENNReal.ofReal ((Icc (x-1) (x+1)).indicator (fun _ => D) y)) =
      (Icc (x-1) (x+1)).indicator (fun _ => ENNReal.ofReal D) :=
    (indicator_comp_of_zero ENNReal.ofReal_zero).symm
  rw [he, lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Icc, ← ENNReal.ofReal_mul hD]
  congr 1
  ring

/-- Both absolute Schur integrals, uniform in momentum and nonnegative spectator energy. -/
theorem radialEnergyCommuteKernel_schur (ϑ : Cutoff) {width : Option ℝ} (hw : WidthValid width)
    {B : ℝ} (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B) (v : Space3)
    {S : ℝ} (hS : 0 ≤ S) (a : ℝ) :
    (∀ x, (∫⁻ y, ENNReal.ofReal |radialEnergyCommuteKernel ϑ width v S a x y|) ≤
      ENNReal.ofReal (radialEnergyCommuteSchurBound width B a)) ∧
    (∀ y, (∫⁻ x, ENNReal.ofReal |radialEnergyCommuteKernel ϑ width v S a x y|) ≤
      ENNReal.ofReal (radialEnergyCommuteSchurBound width B a)) := by
  cases width with
  | some w => exact radial_energy_power_schur ϑ B hB hcut v hS hw.1 hw.2 a
  | none =>
    have he (z : ℝ) := lintegral_window_majorant (radialEnergyCommuteEntryBound_nonneg hB a) z
    simp only [radialEnergyCommuteSchurBound, Option.getD_none, mul_one]
    constructor
    · intro x
      rw [← he x]
      exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal
        (abs_radialEnergyCommuteKernel_le ϑ hw hB hcut v hS a x y)
    · intro y
      rw [← he y]
      refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
      have hmem : y ∈ Icc (x-1) (x+1) ↔ x ∈ Icc (y-1) (y+1) := by
        constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
      convert abs_radialEnergyCommuteKernel_le ϑ hw hB hcut v hS a x y using 1
      by_cases hx : x ∈ Icc (y-1) (y+1)
      · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx (hmem.mp h))]

theorem measurable_radialEnergyCommuteKernel {X : Type*} [MeasurableSpace X] (ϑ : Cutoff)
    (width : Option ℝ) {v : X → Space3} {S : X → ℝ} (hv : Measurable v) (hS : Measurable S)
    (a : ℝ) : Measurable (fun z : (X × ℝ) × ℝ =>
      radialEnergyCommuteKernel ϑ width (v z.1.1) (S z.1.1) a z.1.2 z.2) := by
  have hc := (ϑ.smooth 0).continuous.measurable
  cases width <;> unfold radialEnergyCommuteKernel kernel effectiveWidth radialEnergy momentumAt massAt <;>
    fun_prop

end QG.Scalar.Scattering
