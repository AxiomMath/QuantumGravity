import QG.Scalar.Scattering.Shifts.HardShiftMarkedPointwise
import QG.Scalar.Scattering.Shifts.HardShiftDyadicSum
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Phase-uniform squared norm and strong free limits of each marked
component on the physical invariant three-body spectrum. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private measurable_shiftTotal measurable_shiftRadius
  from QG.Scalar.Scattering.Shifts.HardShiftMeasurable

private theorem hardShiftMarked_coeff_le (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) {k : Shell 3} (hk : massShell k)
    (hm : hardShiftMask c B (arguments k) ≠ 0) (i : Fin 2) (a : Component) :
    ‖((-c.vertex * hardShiftMask c B (arguments k) / (2 * radius k) : ℝ) : ℂ) *
        (soft k i a : ℂ)‖ ≤ |c.vertex| * (energy k / radius k) := by
  have hr : 0 < radius k := norm_pos_iff.mpr (hk.1 2)
  have h2r : 0 < 2 * radius k := by positivity
  have he : 0 < energy k := (norm_nonneg _).trans_lt (future_total_of_massShell hk)
  have hn := (hardShiftMask_geometry c hB hsmall k hk hm).1.2.2.1
  have hmask := hardShiftMask_bounds c B (arguments k)
  have hsoft := hardShiftSoft_le k i hk hn a
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_div, abs_mul, abs_neg, abs_of_nonneg hmask.1, abs_of_pos h2r]
  calc
    _ ≤ (|c.vertex| * 1 / (2 * radius k)) * (2 * energy k) := by
      gcongr
      exact hmask.2
    _ = _ := by ring

def hardShiftMarkedMajorant (c : Constants) (B D : ℝ) (u : Sector 2) (k : Shell 3) : ℝ≥0∞ :=
  (2 * ENNReal.ofReal (|c.vertex|^2)) *
    ∑ i : Fin 2, hardShiftCutSquare c B D i (hardShiftSpinSquare u) k

set_option maxHeartbeats 1000000 in
theorem hardShiftFreeMarked_sq_le (c : Constants) {B D : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (t : ℝ) {u : Sector 2}
    (hu : ∀ j, Measurable (fun p => u p j)) (hs : ∀ p, SpinScreened p (u p))
    (k : Shell 3) (a : Spins 3) :
    ENNReal.ofReal (‖hardShiftFreeMarked c B D t u k a‖ ^ 2) ≤
      hardShiftMarkedMajorant c B D u k := by
  unfold hardShiftFreeMarked
  split_ifs with h
  · let C : ℂ := ↑(-c.vertex * hardShiftMask c B (arguments k) / (2 * radius k) : ℝ)
    let I (i : Fin 2) := ∫ z, hardShiftFreePhase c t k i z *
      sample c k i (fun j => a j.castSucc) u z ∂sampleMeasure
    let W (i : Fin 2) := (C * (soft k i (a 2) : ℂ)) * I i
    have hE : 0 ≤ energy k := ((norm_nonneg _).trans_lt (future_total_of_massShell h.1)).le
    have hC : 0 ≤ |c.vertex| * (energy k / radius k) :=
      mul_nonneg (abs_nonneg _) (div_nonneg hE (norm_nonneg _))
    have hb (i : Fin 2) :
        ENNReal.ofReal (‖W i‖^2) ≤
        ENNReal.ofReal (|c.vertex|^2) * hardShiftCutSquare c B D i (hardShiftSpinSquare u) k := by
      have hI := (hardShiftFreeSample_pointwise c hB hsmall h.1 h.2.1 t i
        (fun j => a j.castSucc) hu hs).1
      have hc := hardShiftMarked_coeff_le c hB hsmall h.1 h.2.1 i (a 2)
      unfold hardShiftCutSquare
      rw [ite_eq_left h, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg |c.vertex|), ← mul_pow]
      calc
        ENNReal.ofReal (‖W i‖^2) ≤ ENNReal.ofReal ((|c.vertex| * (energy k / radius k) * ‖I i‖)^2) := by
          apply ENNReal.ofReal_le_ofReal
          have hd : ‖W i‖ ≤ (|c.vertex| * (energy k / radius k)) * ‖I i‖ := by
            change ‖(C * (soft k i (a 2) : ℂ)) * I i‖ ≤ _
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
          exact pow_le_pow_left₀ (norm_nonneg _) hd 2
        _ = ENNReal.ofReal ((|c.vertex| * (energy k / radius k))^2) *
            ENNReal.ofReal (‖I i‖^2) := by rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
        _ ≤ _ := mul_le_mul_right hI _
    have hsum : (∑ i : Fin 2, W i) =
        C * ∑ i : Fin 2, (soft k i (a 2) : ℂ) * I i := by
      simp_rw [Finset.mul_sum, W, mul_assoc]
    have hsquare : ‖∑ i : Fin 2, W i‖^2 ≤ 2 * ∑ i : Fin 2, ‖W i‖^2 := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      nlinarith [sq_nonneg (‖W 0‖ - ‖W 1‖)]
    change ENNReal.ofReal (‖C * ∑ i : Fin 2, (soft k i (a 2) : ℂ) * I i‖^2) ≤ _
    rw [← hsum]
    calc
      _ ≤ ENNReal.ofReal (2 * ∑ i : Fin 2, ‖W i‖^2) := ENNReal.ofReal_le_ofReal hsquare
      _ = 2 * ∑ i : Fin 2, ENNReal.ofReal (‖W i‖^2) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_sum_of_nonneg]
        · norm_num
        · exact fun _ _ => sq_nonneg _
      _ ≤ _ := by
        unfold hardShiftMarkedMajorant
        rw [mul_assoc, Finset.mul_sum (a := ENNReal.ofReal (|c.vertex|^2))]
        exact mul_le_mul_right (Finset.sum_le_sum fun i _ => hb i) _
  · simp

private theorem measurableSet_hardShiftCut (c : Constants) (B D : ℝ) :
    MeasurableSet {k : Shell 3 | massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ D} := by
  have hT : Measurable (total (n := 3)) := measurable_shiftTotal
  have hE : Measurable energy := hT.fst
  have hEq : {k : Shell 3 | massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ D} =
      {k | massShell k ∧ hardShiftMask c B (arguments k) ≠ 0} ∩ energy ⁻¹' Iic D := by
    ext k
    exact and_assoc.symm
  rw [hEq]
  exact (measurableSet_hardShiftActive c B).inter (hE measurableSet_Iic)

theorem measurable_hardShiftCutSquare (c : Constants) (B D : ℝ) (i : Fin 2)
    {F : Shell 2 → ℝ≥0∞} (hF : Measurable F) :
    Measurable (hardShiftCutSquare c B D i F) := by
  have hT : Measurable (total (n := 3)) := measurable_shiftTotal
  have hE : Measurable energy := hT.fst
  have hw : Measurable (fun k : Shell 3 => ENNReal.ofReal ((energy k / radius k)^2)) :=
    ((hE.div measurable_shiftRadius).pow_const 2).ennreal_ofReal
  exact (hw.mul (measurable_hardShiftRowTest c i hF)).piecewise
    (measurableSet_hardShiftCut c B D) measurable_const

theorem hardShiftSchurConstant_lt_top (c : Constants) : hardShiftSchurConstant c < ⊤ := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  exact ENNReal.mul_lt_top (measure_lt_top solid _) ENNReal.ofReal_lt_top

theorem hardShiftCutSquare_integrable (c : Constants) {B D : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (hD : 0 < D) (hDc : D ≤ c.mass) (i : Fin 2)
    {F : Shell 2 → ℝ≥0∞} (hF : Measurable F)
    (hfin : (∫⁻ p, F p ∂occupationSpectralMeasure 0) < ⊤) :
    (∫⁻ k, hardShiftCutSquare c B D i F k ∂occupationSpectralMeasure 1) < ⊤ := by
  refine (hardShiftCutSquare_bound c hB hsmall hD hDc i hF).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num)
    (ENNReal.mul_lt_top (hardShiftSchurConstant_lt_top c) ENNReal.ofReal_lt_top)) hfin

theorem hardShiftMarkedMajorant_integrable (c : Constants) {B D : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (hD : 0 < D) (hDc : D ≤ c.mass) {u : Sector 2}
    (hu : ∀ j, Measurable (fun p => u p j))
    (hfin : (∫⁻ p, hardShiftSpinSquare u p ∂occupationSpectralMeasure 0) < ⊤) :
    (∫⁻ k, hardShiftMarkedMajorant c B D u k ∂occupationSpectralMeasure 1) < ⊤ := by
  let F := hardShiftSpinSquare u
  have hF : Measurable F := measurable_hardShiftSpinSquare hu
  have hM (i : Fin 2) := measurable_hardShiftCutSquare c B D i hF
  change (∫⁻ k, (2 * ENNReal.ofReal (|c.vertex|^2)) *
    ∑ i : Fin 2, hardShiftCutSquare c B D i F k ∂occupationSpectralMeasure 1) < ⊤
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hM i), lintegral_finsetSum _ (fun i _ => hM i)]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
    (ENNReal.sum_lt_top.mpr fun i _ => hardShiftCutSquare_integrable c hB hsmall hD hDc i hF hfin)

end QG.Scalar.Scattering
