import QG.Scalar.Scattering.LateTime.Groups.LogMassMeasure
import QG.Scalar.Scattering.Radial.RadialPrincipalValue

/-! The energy differences in the two weighted radial commutators cancel the
diagonal singularity, including when a fixed spectator energy is present. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

def radialEnergy (ϑ : Cutoff) (v : Space3) (S y : ℝ) : ℝ :=
  S + (momentumAt ϑ v y).1

theorem radialEnergy_pos (ϑ : Cutoff) (v : Space3) {S : ℝ} (hS : 0 ≤ S) (y : ℝ) :
    0 < radialEnergy ϑ v S y :=
  add_pos_of_nonneg_of_pos hS ((norm_nonneg v).trans_lt (momentumAt_future ϑ v y))

theorem hasDerivAt_log_radialEnergy (ϑ : Cutoff) (v : Space3) {S : ℝ} (hS : 0 ≤ S) (y : ℝ) :
    HasDerivAt (fun z => Real.log (radialEnergy ϑ v S z))
      (massAt ϑ y ^ 2 / (momentumAt ϑ v y).1 / radialEnergy ϑ v S y) y :=
  ((hasDerivAt_momentumAt_energy ϑ v y).const_add S).log (radialEnergy_pos ϑ v hS y).ne'

/-- The logarithmic derivative of total energy is bounded by one globally,
uniformly in the fixed spatial momentum and all spectator energies. -/
theorem abs_log_radialEnergy_sub_le (ϑ : Cutoff) (v : Space3) {S : ℝ} (hS : 0 ≤ S)
    (x y : ℝ) :
    |Real.log (radialEnergy ϑ v S x) - Real.log (radialEnergy ϑ v S y)| ≤ |x - y| := by
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← one_mul ‖x - y‖]
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
    (fun z _ => (hasDerivAt_log_radialEnergy ϑ v hS z).differentiableAt)
    (fun z _ => ?_) convex_univ (mem_univ y) (mem_univ x)
  have hE : 0 < (momentumAt ϑ v z).1 := (norm_nonneg v).trans_lt (momentumAt_future ϑ v z)
  have hsq : (momentumAt ϑ v z).1 ^ 2 = ‖v‖ ^ 2 + massAt ϑ z ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hle : (momentumAt ϑ v z).1 ≤ radialEnergy ϑ v S z := by
    unfold radialEnergy
    linarith
  have hn := div_nonneg (div_nonneg (sq_nonneg (massAt ϑ z)) hE.le) (radialEnergy_pos ϑ v hS z).le
  rw [(hasDerivAt_log_radialEnergy ϑ v hS z).deriv, Real.norm_of_nonneg hn,
    div_le_one (radialEnergy_pos ϑ v hS z), div_le_iff₀ hE]
  calc
    massAt ϑ z ^ 2 ≤ (momentumAt ϑ v z).1 ^ 2 := by rw [hsq]; exact le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hle hE.le

private theorem abs_exp_sub_one_le {d : ℝ} (A : ℝ) (hd : |d| ≤ A) :
    |Real.exp d - 1| ≤ Real.exp A * |d| := by
  have hzero : 0 ∈ Icc (-A) A := by
    have hA := (abs_nonneg d).trans hd
    exact ⟨by linarith, hA⟩
  have hh : ‖Real.exp d - Real.exp 0‖ ≤ Real.exp A * ‖d - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (-A) A)
      (fun r _ => (Real.hasDerivAt_exp r).differentiableAt) ?_ (convex_Icc _ _) hzero (abs_le.mp hd)
    intro r hr
    rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr hr.2
  simpa only [sub_zero, Real.exp_zero, Real.norm_eq_abs] using hh

/-- This quotient is the factor left when an energy power is commuted past
the radial transform and the input is weighted by its inverse. -/
theorem abs_radialEnergy_pow_ratio_sub_le (ϑ : Cutoff) (v : Space3) {S : ℝ} (hS : 0 ≤ S)
    (a x y : ℝ) (hxy : |x - y| ≤ 1) :
    |(radialEnergy ϑ v S x / radialEnergy ϑ v S y) ^ a - 1| ≤
      (Real.exp |a| * |a|) * |x - y| := by
  let d := Real.log (radialEnergy ϑ v S x) - Real.log (radialEnergy ϑ v S y)
  have hd : |d| ≤ |x - y| := abs_log_radialEnergy_sub_le ϑ v hS x y
  have had : |a * d| ≤ |a| * |x - y| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  have hA : |a * d| ≤ |a| := had.trans (mul_le_of_le_one_right (abs_nonneg _) hxy)
  have he : (radialEnergy ϑ v S x / radialEnergy ϑ v S y) ^ a = Real.exp (a * d) := by
    rw [Real.rpow_def_of_pos (div_pos (radialEnergy_pos ϑ v hS x) (radialEnergy_pos ϑ v hS y)),
      Real.log_div (radialEnergy_pos ϑ v hS x).ne' (radialEnergy_pos ϑ v hS y).ne']
    congr 1
    exact mul_comm _ _
  rw [he, mul_assoc]
  exact (abs_exp_sub_one_le _ hA).trans (mul_le_mul_of_nonneg_left had (Real.exp_pos _).le)

theorem abs_radialEnergy_pow_ratio_le (ϑ : Cutoff) (v : Space3) {S : ℝ} (hS : 0 ≤ S)
    (a x y : ℝ) (hxy : |x - y| ≤ 1) :
    |(radialEnergy ϑ v S x / radialEnergy ϑ v S y) ^ a| ≤ Real.exp |a| := by
  let R := radialEnergy ϑ v S x / radialEnergy ϑ v S y
  have hR : 0 < R := div_pos (radialEnergy_pos ϑ v hS x) (radialEnergy_pos ϑ v hS y)
  rw [abs_of_pos (Real.rpow_pos_of_pos hR a), Real.rpow_def_of_pos hR, Real.exp_le_exp]
  dsimp only [R]
  rw [Real.log_div (radialEnergy_pos ϑ v hS x).ne' (radialEnergy_pos ϑ v hS y).ne']
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg a)
    ((abs_log_radialEnergy_sub_le ϑ v hS x y).trans hxy)

private theorem radialCutoff_abs_le_one (m : ℝ) (hm : 0 < m) (z : ℝ) :
    |(radialCutoff m hm).value z| ≤ 1 := by
  change |Real.smoothTransition (3 - 4 * z ^ 2 - 1)| ≤ 1
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem kernel_fixed_width_eq_zero (ϑ : Cutoff) {w : ℝ} (hw : 0 < w)
    {x y : ℝ} (h : w ≤ |x - y|) : kernel ϑ (some w) x y = 0 := by
  have hr : 1 ≤ |(x - y) / w| := by rw [abs_div, abs_of_pos hw, le_div_iff₀ hw, one_mul]; exact h
  have hv : ϑ.value ((x - y) / w) = 0 := by
    by_contra hne
    exact (not_lt_of_ge hr) (abs_lt.mpr (ϑ.support (subset_closure hne)))
  simp [kernel, effectiveWidth, hv]

private theorem lintegral_fixed_width_majorant (ϑ : Cutoff) {w : ℝ} (hw : 0 < w)
    (B : ℝ) (hB : 0 ≤ B) (hϑ : ∀ z, |ϑ.value z| ≤ B) {C : ℝ} (hC : 0 ≤ C)
    (F : ℝ → ℝ → ℝ) (hF : ∀ x y, |x - y| < w → |F x y| ≤ C * |x - y|) :
    (∀ x, (∫⁻ y, ENNReal.ofReal |kernel ϑ (some w) x y * F x y|) ≤
       ENNReal.ofReal (2 * w * (B * C / Real.pi))) ∧
    (∀ y, (∫⁻ x, ENNReal.ofReal |kernel ϑ (some w) x y * F x y|) ≤
       ENNReal.ofReal (2 * w * (B * C / Real.pi))) := by
  have hpoint (x y : ℝ) : |kernel ϑ (some w) x y * F x y| ≤
      (Icc (x - w) (x + w)).indicator (fun _ => B * C / Real.pi) y := by
    by_cases h : |x - y| < w
    · obtain ⟨h₁, h₂⟩ := abs_lt.mp h
      rw [indicator_of_mem (show y ∈ Icc (x - w) (x + w) from ⟨by linarith, by linarith⟩)]
      by_cases he : x = y
      · subst y
        simpa [kernel] using (show 0 ≤ B * C / Real.pi by positivity)
      · unfold kernel effectiveWidth
        rw [abs_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos]
        have hz : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr he)
        calc
          |ϑ.value ((x - y) / w)| / (Real.pi * |x - y|) * |F x y| ≤
              B / (Real.pi * |x - y|) * (C * |x - y|) :=
            mul_le_mul (div_le_div_of_nonneg_right (hϑ _) (by positivity)) (hF x y h)
              (abs_nonneg _) (by positivity)
          _ = _ := by field_simp
    · rw [kernel_fixed_width_eq_zero ϑ hw (le_of_not_gt h), zero_mul, abs_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
  have hI (x : ℝ) : (∫⁻ y, ENNReal.ofReal
      ((Icc (x - w) (x + w)).indicator (fun _ => B * C / Real.pi) y)) =
      ENNReal.ofReal (2 * w * (B * C / Real.pi)) := by
    have he : (fun y => ENNReal.ofReal
        ((Icc (x - w) (x + w)).indicator (fun _ => B * C / Real.pi) y)) =
        (Icc (x - w) (x + w)).indicator (fun _ => ENNReal.ofReal (B * C / Real.pi)) :=
      (indicator_comp_of_zero ENNReal.ofReal_zero).symm
    rw [he]
    rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  constructor
  · intro x
    rw [← hI x]
    exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hpoint x y)
  · intro y
    rw [← hI y]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    convert hpoint x y using 1
    have hmem : y ∈ Icc (x - w) (x + w) ↔ x ∈ Icc (y - w) (y + w) := by
      constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hx : x ∈ Icc (y - w) (y + w)
    · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx (hmem.mp h))]

/-- Both absolute row and column integrals are (O(w)), uniformly in
spatial momentum, spectator energy and the output or input log mass. -/
theorem radial_energy_power_schur (ϑ : Cutoff) (B : ℝ) (hB : 0 ≤ B)
    (hϑ : ∀ z, |ϑ.value z| ≤ B) (v : Space3) {S w : ℝ} (hS : 0 ≤ S) (hw : 0 < w)
    (hw₁ : w ≤ 1) (a : ℝ) :
    let K := fun x y => kernel ϑ (some w) x y *
      ((radialEnergy ϑ v S x / radialEnergy ϑ v S y) ^ a - 1)
    let b := ENNReal.ofReal (2 * w * (B * (Real.exp |a| * |a|) / Real.pi))
    (∀ x, (∫⁻ y, ENNReal.ofReal |K x y|) ≤ b) ∧
      (∀ y, (∫⁻ x, ENNReal.ofReal |K x y|) ≤ b) :=
  lintegral_fixed_width_majorant ϑ hw B hB hϑ (by positivity) _
    (fun x y hxy => abs_radialEnergy_pow_ratio_sub_le ϑ v hS a x y (hxy.le.trans hw₁))

/-- Absolute row and column bounds for the second, conjugated energy
commutator, including the unchanged spectator energy in all weights. -/
theorem radial_energy_weighted_schur (ϑ : Cutoff) (B : ℝ) (hB : 0 ≤ B)
    (hϑ : ∀ z, |ϑ.value z| ≤ B) (v : Space3) {S w : ℝ} (hS : 0 ≤ S) (hw : 0 < w)
    (hw₁ : w ≤ 1) (a : ℝ) :
    let K := fun x y =>
      let R := radialEnergy ϑ v S x / radialEnergy ϑ v S y
      kernel ϑ (some w) x y * (R ^ a * (R - 1))
    let b := ENNReal.ofReal (2 * w * (B * (Real.exp |a| * Real.exp 1) / Real.pi))
    (∀ x, (∫⁻ y, ENNReal.ofReal |K x y|) ≤ b) ∧
      (∀ y, (∫⁻ x, ENNReal.ofReal |K x y|) ≤ b) := by
  refine lintegral_fixed_width_majorant ϑ hw B hB hϑ (by positivity) _ (fun x y hxy => ?_)
  have h := abs_radialEnergy_pow_ratio_sub_le ϑ v hS 1 x y (hxy.le.trans hw₁)
  have ha := abs_radialEnergy_pow_ratio_le ϑ v hS a x y (hxy.le.trans hw₁)
  simp only [Real.rpow_one, abs_one, mul_one] at h
  rw [abs_mul, mul_assoc]
  exact mul_le_mul ha h (abs_nonneg _) (Real.exp_pos _).le

end QG.Scalar.Scattering
