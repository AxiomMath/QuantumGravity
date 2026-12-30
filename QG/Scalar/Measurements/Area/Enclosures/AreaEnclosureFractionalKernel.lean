import QG.Scalar.Measurements.Area.Focusing.FlatConePairing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Evaluation of the fractional kernel through the unit interval Fourier transform. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal FourierTransform

namespace QG.Scalar.Laboratory

open private LineL2 line_fourier_ae_eq_L2 line_fourier_integral_norm_sq
  from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

/-- The Fourier multiplier of the displacement by `h` in the physical angular
frequency convention, divided by the squared displacement. -/
def areaEnclosureDifferenceKernel (p h : ℝ) : ℝ :=
  ‖Complex.exp (-Complex.I * ((p*h : ℝ) : ℂ)) - 1‖^2 / h^2

private theorem areaEnclosureDifferenceKernel_nonneg (p h : ℝ) :
    0 ≤ areaEnclosureDifferenceKernel p h := by
  unfold areaEnclosureDifferenceKernel
  positivity

private theorem areaEnclosure_box_fourier (p : ℝ) (hp : p ≠ 0) :
    (𝓕 ((Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)))) p =
      (Complex.exp (-Complex.I * (((2 * Real.pi)*p : ℝ) : ℂ)) - 1) /
        (-Complex.I * (((2 * Real.pi)*p : ℝ) : ℂ)) := by
  let c := -Complex.I * (((2 * Real.pi)*p : ℝ) : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) hp))
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hIntegrand : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * p) * Complex.I) •
      (Ioc 0 1).indicator (fun _ => (1 : ℂ)) v) =
      (Ioc 0 1).indicator (fun v : ℝ => Complex.exp (c * v)) := by
    funext v
    by_cases hv : v ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem hv, indicator_of_mem hv, smul_eq_mul, mul_one]
      congr 1
      push_cast [c]
      ring
    · rw [indicator_of_notMem hv, indicator_of_notMem hv, smul_zero]
  rw [hIntegrand, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex hc]
  simp [c]

private theorem areaEnclosureDifferenceKernel_base :
    Integrable (areaEnclosureDifferenceKernel (2*Real.pi)) ∧
      (∫ h, areaEnclosureDifferenceKernel (2*Real.pi) h) = (2*Real.pi)^2 := by
  let g := (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ))
  have hVol : volume (Ioc (0 : ℝ) 1) = 1 := by simp [Real.volume_Ioc]
  have hg (p : ℝ≥0∞) : MemLp g p volume :=
    memLp_indicator_const p measurableSet_Ioc.nullMeasurableSet 1 (Or.inr (hVol.trans_ne ENNReal.one_ne_top))
  have hg1 : Integrable g := memLp_one_iff_integrable.mp (hg 1)
  let x0 : LineL2 := (hg 2).toLp g
  let y0 : LineL2 := 𝓕 x0
  have hFour := line_fourier_ae_eq_L2 hg1 (hg 2)
  have hEq : areaEnclosureDifferenceKernel (2*Real.pi) =ᵐ[volume]
      fun h => (2*Real.pi)^2 * ‖y0 h‖^2 := by
    have hn : ∀ᵐ h : ℝ, h ≠ 0 := by
      rw [ae_iff]
      simp [show ({a : ℝ | a = 0}) = {0} from Set.ofPred_eq_eq_singleton]
    filter_upwards [hFour, hn] with h hF hn
    change (𝓕 g) h = y0 h at hF
    rw [← hF, areaEnclosure_box_fourier h hn, areaEnclosureDifferenceKernel]
    simp only [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      div_pow, sq_abs, mul_pow]
    field_simp [Real.pi_ne_zero, hn]
  have hyInt : Integrable (fun h => ‖y0 h‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp y0).aestronglyMeasurable).mp (Lp.memLp y0)
  refine ⟨(hyInt.const_mul _).congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq, integral_const_mul, line_fourier_integral_norm_sq]
  have hx : (∫ x, ‖x0 x‖^2) = ∫ x, ‖g x‖^2 :=
    integral_congr_ae ((hg 2).coeFn_toLp.mono fun x h => by
      change ‖x0 x‖^2 = ‖g x‖^2
      rw [show x0 x = g x from h])
  rw [hx]
  have hgSq : (fun x => ‖g x‖^2) = (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [g, hx]
  rw [hgSq, integral_indicator measurableSet_Ioc, setIntegral_const]
  simp [Measure.real, hVol]

/-- The full signed displacement integral is exactly `2π |p|`. -/
theorem areaEnclosureDifferenceKernel_integral (p : ℝ) :
    Integrable (areaEnclosureDifferenceKernel p) ∧
      (∫ h, areaEnclosureDifferenceKernel p h) = 2*Real.pi*|p| := by
  rcases eq_or_ne p 0 with rfl | hp
  · have he : areaEnclosureDifferenceKernel 0 = 0 := funext fun h => by
      simp [areaEnclosureDifferenceKernel]
    simp [he]
  · let A : ℝ := 2*Real.pi
    have hA : 0 < A := by dsimp [A]; positivity
    let r := p/A
    have hr : r ≠ 0 := div_ne_zero hp hA.ne'
    have hScale (h : ℝ) : A*(r*h) = p*h := by dsimp [r]; field_simp [hA.ne']
    have he : areaEnclosureDifferenceKernel p = fun h => r^2 * areaEnclosureDifferenceKernel A (r*h) := by
      funext h
      unfold areaEnclosureDifferenceKernel
      rw [hScale]
      rcases eq_or_ne h 0 with rfl | hh
      · simp
      · field_simp [hr, hh]
    obtain ⟨hI,hV⟩ := areaEnclosureDifferenceKernel_base
    change Integrable (areaEnclosureDifferenceKernel A) at hI
    change (∫ h, areaEnclosureDifferenceKernel A h) = A^2 at hV
    rw [he]
    refine ⟨(hI.comp_mul_left' hr).const_mul _, ?_⟩
    rw [integral_const_mul, Measure.integral_comp_mul_left, hV]
    change r^2 * (|r⁻¹| * A^2) = A*|p|
    rw [abs_inv, ← sq_abs r, abs_div, abs_of_pos hA]
    field_simp [hA.ne', abs_ne_zero.mpr hp]

/-- The same evaluation for the nonnegative kernel used by Tonelli. -/
theorem areaEnclosureDifferenceKernel_lintegral (p : ℝ) :
    (∫⁻ h, ENNReal.ofReal (areaEnclosureDifferenceKernel p h)) =
      ENNReal.ofReal (2*Real.pi*|p|) := by
  obtain ⟨hi,hEq⟩ := areaEnclosureDifferenceKernel_integral p
  rw [← hEq, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (areaEnclosureDifferenceKernel_nonneg p))]

end QG.Scalar.Laboratory
