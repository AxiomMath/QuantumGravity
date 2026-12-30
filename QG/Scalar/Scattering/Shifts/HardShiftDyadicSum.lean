import QG.Scalar.Scattering.Shifts.HardShiftPhysicalSchur
import Mathlib.Analysis.SpecificLimits.Basic

/-! Summation of the physical hard-shift Schur prices down to zero
energy. The bound tends to zero with the lab-energy ceiling. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

/-- A common linear price for the squared dyadic Schur bounds. -/
def hardShiftSchurConstant (c : Constants) : ℝ≥0∞ :=
  solid univ * ENNReal.ofReal
    ((Real.log 32 + 4) / ((2 * Real.pi)^3 * 2) * (18 * hardShiftJitterBound) * c.mass)

private theorem abs_log_le_div_sqrt {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    |Real.log x| ≤ 2 / Real.sqrt x := by
  have hs := Real.sqrt_pos.mpr hx
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv, Real.log_sqrt hx.le] at h
  rw [abs_of_nonpos (Real.log_nonpos hx.le hx₁)]
  simp only [div_eq_mul_inv] at *
  linarith

theorem hardShiftSlabPrice_le (c : Constants) {h : ℝ} (hh : 0 < h)
    (hm : h ≤ c.mass) : hardShiftSlabPrice c h ≤ hardShiftSchurConstant c * ENNReal.ofReal h := by
  let C := (2 * Real.pi)^3 * 2
  let x := h / c.mass
  let y := Real.sqrt x
  let L := Real.log 32
  let J := hardShiftJitterBound
  have hc : 0 < c.mass := hh.trans_le hm
  have hx : 0 < x := div_pos hh hc
  have hx₁ : x ≤ 1 := (div_le_one hc).mpr hm
  have hy : 0 < y := Real.sqrt_pos.mpr hx
  have hy₁ : y ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx₁
  have hL : 0 ≤ L := Real.log_nonneg (by norm_num)
  have hJ : 0 ≤ J := hardShiftJitterBound_nonneg
  have hC : 0 < C := by unfold C; positivity
  have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.le hx₁
  have hlog' := abs_log_le_div_sqrt hx hx₁
  change |Real.log x| ≤ 2 / y at hlog'
  have hinv : 1 ≤ y⁻¹ := (one_le_inv₀ hy).mpr hy₁
  have ha : L - 2 * Real.log x ≤ (L + 4) / y := by
    rw [abs_of_nonpos hlog] at hlog'
    have hL' := mul_le_mul_of_nonneg_left hinv hL
    simp only [div_eq_mul_inv, add_mul] at *
    linarith
  have hb : 1 + |Real.log x| ≤ 3 / y := by
    simp only [div_eq_mul_inv] at *
    linarith
  change (solid univ * ENNReal.ofReal (h^2 / C * (L - 2 * Real.log x))) *
    ENNReal.ofReal (J * (1 + |Real.log x|) * 6) ≤
    (solid univ * ENNReal.ofReal ((L + 4) / C * (18 * J) * c.mass)) * ENNReal.ofReal h
  rw [mul_assoc (solid univ), mul_assoc (solid univ)]
  rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (sq_nonneg h) hC.le) (by linarith)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (L + 4) / C * (18 * J) * c.mass)]
  apply mul_le_mul_right _ _
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (h^2 / C * ((L + 4) / y)) * (J * (3 / y) * 6) := by
      gcongr
    _ = ((L + 4) / C * (18 * J)) * (h / y)^2 := by ring
    _ = _ := by
      have hy₂ : y^2 = h/c.mass := Real.sq_sqrt hx.le
      rw [div_pow, hy₂]
      field_simp

def hardShiftDyad (D : ℝ) (j : ℕ) : ℝ := D / 2 * (2 : ℝ)⁻¹ ^ j

private theorem mem_hardShiftDyad {D e : ℝ} (he : 0 < e) (hD : e ≤ D) :
    ∃ j, e ∈ Icc (hardShiftDyad D j) (2 * hardShiftDyad D j) := by
  have hD₀ := he.trans_le hD
  obtain ⟨j, hj₁, hj₂⟩ := exists_nat_pow_near_of_lt_one (div_pos he hD₀)
    ((div_le_one hD₀).mpr hD) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨j, ?_, ?_⟩
  · have h := (lt_div_iff₀ hD₀).mp hj₁
    unfold hardShiftDyad
    rw [pow_succ] at h
    convert h.le using 1; ring
  · have h := (div_le_iff₀ hD₀).mp hj₂
    unfold hardShiftDyad
    convert h using 1; ring

/-- The full outgoing row majorant below the specified energy ceiling. -/
def hardShiftCutSquare (c : Constants) (B D : ℝ) (i : Fin 2)
    (F : Shell 2 → ℝ≥0∞) (k : Shell 3) : ℝ≥0∞ :=
  if massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ D then
    ENNReal.ofReal ((energy k / radius k)^2) *
      ∫⁻ z, F (incoming c k i z.1 z.2) ∂hardShiftRowMeasure k
  else 0

set_option maxHeartbeats 1000000 in
theorem hardShiftCutSquare_bound (c : Constants) {B D : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (hD : 0 < D) (hDc : D ≤ c.mass) (i : Fin 2)
    {F : Shell 2 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k, hardShiftCutSquare c B D i F k ∂occupationSpectralMeasure 1) ≤
      (4 * (hardShiftSchurConstant c * ENNReal.ofReal D)) *
        ∫⁻ p, F p ∂occupationSpectralMeasure 0 := by
  let h := hardShiftDyad D
  have hh (j : ℕ) : 0 < h j := by
    unfold h hardShiftDyad
    positivity
  have hupper (j : ℕ) : 2 * h j ≤ D := by
    have hp := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (n := j)
    calc
      _ = D * (2 : ℝ)⁻¹ ^ j := by unfold h hardShiftDyad; ring
      _ ≤ D := mul_le_of_le_one_right hD.le hp
  let g (j : ℕ) := hardShiftSlabSquare c B (h j) i F
  have hg (j : ℕ) := measurable_hardShiftSlabSquare c B (h j) i hF
  have hpoint (k : Shell 3) : hardShiftCutSquare c B D i F k ≤ ∑' j, 4 * g j k := by
    unfold hardShiftCutSquare
    split_ifs with good
    · have he := (norm_nonneg (total k).2).trans_lt (future_total_of_massShell good.1)
      obtain ⟨j,hj⟩ := mem_hardShiftDyad he good.2.2
      refine le_trans ?_ (ENNReal.le_tsum (f := fun j => 4 * g j k) j)
      unfold g hardShiftSlabSquare
      rw [ite_eq_left ⟨good.1, good.2.1, hj⟩, ← mul_assoc,
        show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      have hr : 0 < radius k := norm_pos_iff.mpr (good.1.1 2)
      have hdiv : energy k / radius k ≤ 2 * h j / radius k :=
        div_le_div_of_nonneg_right hj.2 hr.le
      have hsq := pow_le_pow_left₀ (div_nonneg (show 0 ≤ energy k from he.le) hr.le) hdiv 2
      calc
        _ ≤ (2 * h j / radius k)^2 := hsq
        _ = _ := by ring
    · exact bot_le
  have hs : (∑' j, ENNReal.ofReal (h j)) = ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (hh j).le)]
    · congr 1
      change (∑' j : ℕ, D / 2 * (2 : ℝ)⁻¹ ^ j) = D
      rw [tsum_mul_left, tsum_geometric_inv_two]
      ring
    · exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left _
  calc
    _ ≤ ∫⁻ k, ∑' j, 4 * g j k ∂occupationSpectralMeasure 1 := lintegral_mono hpoint
    _ = ∑' j, 4 * ∫⁻ k, g j k ∂occupationSpectralMeasure 1 := by
      rw [lintegral_tsum (fun j => ((hg j).const_mul 4).aemeasurable)]
      congr 1
      funext j
      exact lintegral_const_mul 4 (hg j)
    _ ≤ ∑' j, (4 * (hardShiftSchurConstant c * ENNReal.ofReal (h j))) *
        ∫⁻ p, F p ∂occupationSpectralMeasure 0 := by
      apply ENNReal.tsum_le_tsum
      intro j
      rw [mul_assoc]
      gcongr
      exact ((hardShiftSlabSquare_bound c hB hsmall (hh j) ((hupper j).trans hDc) i hF)).trans
        (mul_le_mul_left (hardShiftSlabPrice_le c (hh j) (by linarith [hupper j])) _)
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hs]

end QG.Scalar.Scattering
