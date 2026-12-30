import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationControl
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The signed Picard integral preserves the cap and the simultaneous
exponential bounds expressed by the closed Fourier tests. -/

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Interval

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields

set_option autoImplicit false

local notation "E" => (screenSpace : Type)

theorem orbit_control_mono {W : Space3 → ℝ} {x : E} {R S : ℝ}
    (h : OrbitControl W x R) (hRS : R ≤ S) : OrbitControl W x S :=
  fun z hz hv => (h z hz hv).trans (mul_le_mul_of_nonneg_right hRS (Real.sqrt_nonneg _))

private theorem orbit_picard_control_add {W : Space3 → ℝ} {x y : E} {R S : ℝ}
    (hx : OrbitControl W x R) (hy : OrbitControl W y S) : OrbitControl W (x + y) (R + S) := by
  intro z hz hv
  rw [inner_add_left, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hx z hz hv) (hy z hz hv))

private theorem orbit_picard_control_integral {W : Space3 → ℝ} {f : ℝ → E} {P : ℝ → ℝ}
    (hf : Continuous f) (hP : Continuous P) (s t : ℝ)
    (h : ∀ u ∈ uIoc s t, OrbitControl W (f u) (P u)) :
    OrbitControl W (∫ u in s..t, f u) |∫ u in s..t, P u| := by
  intro z hz hv
  let L : E →L[ℝ] ℝ := innerSL ℝ (orbitPoint hv)
  have hL (x : E) : L x = ⟪x, orbitPoint hv⟫_ℝ := real_inner_comm x (orbitPoint hv)
  rw [← hL, ← L.intervalIntegral_comp_comm (hf.intervalIntegrable s t), ← Real.norm_eq_abs]
  have hBound : ∀ᵐ u ∂volume.restrict (uIoc s t),
      ‖L (f u)‖ ≤ P u * normAmp z := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    exact Eventually.of_forall fun u hu => by
      rw [hL, Real.norm_eq_abs]
      exact h u hu z hz hv
  have he := norm_integral_le_abs_of_norm_le hBound
    ((hP.mul continuous_const).intervalIntegrable s t)
  rw [intervalIntegral.integral_mul_const, abs_mul, abs_of_nonneg (show 0 ≤ normAmp z from
    Real.sqrt_nonneg _)] at he
  exact he

private theorem orbit_picard_exp_integral (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (t : ℝ) :
    |∫ u in (0 : ℝ)..t, B * (A * Real.exp (B * |u|))| = A * Real.exp (B * |t|) - A := by
  have hExp : A ≤ A * Real.exp (B * |t|) :=
    le_mul_of_one_le_right hA (Real.one_le_exp (mul_nonneg hB (abs_nonneg _)))
  rcases le_total 0 t with ht | ht
  · have hDeriv (u : ℝ) : HasDerivAt (fun v => A * Real.exp (B * v))
        (B * (A * Real.exp (B * u))) u := by
      convert ((hasDerivAt_const_mul B).exp.const_mul A :
        HasDerivAt (fun v => A * Real.exp (B * v)) _ u) using 1
      ring
    have hInt := integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun u _ => hDeriv u)
      ((show Continuous (fun u : ℝ => B * (A * Real.exp (B * u))) by fun_prop).intervalIntegrable _ _)
    have hEq : (∫ u in (0 : ℝ)..t, B * (A * Real.exp (B * |u|))) =
        A * Real.exp (B * |t|) - A := by
      rw [intervalIntegral.integral_congr
        (g := fun u => B * (A * Real.exp (B * u))) (fun u hu => by
          rw [uIcc_of_le ht] at hu
          rw [abs_of_nonneg hu.1]), hInt, abs_of_nonneg ht]
      simp
    rw [hEq, abs_of_nonneg (sub_nonneg.mpr hExp)]
  · have hDeriv (u : ℝ) : HasDerivAt (fun v => -A * Real.exp ((-B) * v))
        (B * (A * Real.exp ((-B) * u))) u := by
      convert ((hasDerivAt_const_mul (-B)).exp.const_mul (-A) :
        HasDerivAt (fun v => -A * Real.exp ((-B) * v)) _ u) using 1
      ring
    have hInt := integral_eq_sub_of_hasDerivAt (a := t) (b := 0)
      (fun u _ => hDeriv u)
      ((show Continuous (fun u : ℝ => B * (A * Real.exp ((-B) * u))) by fun_prop).intervalIntegrable _ _)
    rw [integral_symm t 0, abs_neg]
    have hEq : (∫ u in t..(0 : ℝ), B * (A * Real.exp (B * |u|))) =
        A * Real.exp (B * |t|) - A := by
      rw [intervalIntegral.integral_congr
        (g := fun u => B * (A * Real.exp ((-B) * u))) (fun u hu => by
          rw [uIcc_of_le ht] at hu
          simp only [abs_of_nonpos hu.2, mul_neg, neg_mul]), hInt, abs_of_nonpos ht, mul_neg, neg_mul]
      simp [sub_eq_add_neg, add_comm]
    rw [hEq, abs_of_nonneg (sub_nonneg.mpr hExp)]

/-- A uniform cap on the integrand preserves the initial cap up to time two.
The time-dependent bounds preserve the scalar exponential estimates. -/
theorem orbit_picard_integral_bounds {W₀ : Space3 → ℝ} {W : ℕ → Space3 → ℝ}
    {A B : ℕ → ℝ} (hA : ∀ k, 0 ≤ A k) (hB : ∀ k, 0 ≤ B k)
    {x : E} {r : ℝ} (hr : 0 ≤ r) (hx : OrbitControl W₀ x (r / 2))
    (hxMom : ∀ k, OrbitControl (W k) x (A k))
    {f : ℝ → E} (hf : Continuous f) (hfCap : ∀ u, OrbitControl W₀ (f u) (r / 4))
    (hfMom : ∀ u k, OrbitControl (W k) (f u) (B k * (A k * Real.exp (B k * |u|))))
    {t : ℝ} (ht : |t| ≤ 2) :
    OrbitControl W₀ (x + ∫ u in (0 : ℝ)..t, f u) r ∧
      ∀ k, OrbitControl (W k) (x + ∫ u in (0 : ℝ)..t, f u) (A k * Real.exp (B k * |t|)) := by
  constructor
  · have hInt := orbit_picard_control_integral hf
      (continuous_const : Continuous (fun _ : ℝ => r / 4)) 0 t (fun u _ => hfCap u)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ r / 4), mul_comm |t|] at hInt
    apply orbit_control_mono (orbit_picard_control_add hx hInt)
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ r / 4 by positivity)]
  · intro k
    have hInt := orbit_picard_control_integral hf
      (show Continuous (fun u : ℝ => B k * (A k * Real.exp (B k * |u|))) by fun_prop)
      0 t (fun u _ => hfMom u k)
    rw [orbit_picard_exp_integral (A k) (B k) (hA k) (hB k) t] at hInt
    simpa only [add_sub_cancel] using orbit_picard_control_add (hxMom k) hInt

end QG.Scalar.Dynamics.Einstein
