import QG.Approximation.FiniteNets.PlaneCoordinates
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Active Gaussian weight in physical phase coordinates. All constants are independent of the integration variable. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

variable {n : ℕ} {h : ℝ} {V : ActivePlane} {c : Constants} {H : Hilbert}

def temp (h : ℝ) := (4*h)⁻¹

theorem temp_pos (hh : 0 < h) : 0 < temp h := by unfold temp; positivity

def weightG (h : ℝ) (x : PhaseSpace n) := Real.exp (-temp h * ‖x‖^2)

theorem weightG_pos (h : ℝ) (x : PhaseSpace n) : 0 < weightG h x := Real.exp_pos _

theorem weightG_continuous (h : ℝ) : Continuous (weightG (n := n) h) := by
  unfold weightG
  fun_prop

theorem weightG_cast (h : ℝ) (x : PhaseSpace n) :
    (weightG h x : ℂ) = Complex.exp (-(temp h : ℂ) * (‖x‖ : ℂ)^2) := by
  rw [weightG,Complex.ofReal_exp]
  push_cast
  rfl

theorem phase_temp (h s : ℝ) : phase h s = Complex.exp (-2 * Complex.I * temp h * s) := by
  unfold phase temp
  push_cast
  congr 1
  ring

theorem gaussian_int {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : PhaseSpace n => Real.exp (-b * ‖x‖^2)) := by
  have hc : 0 < (b : ℂ).re := hb
  have ha := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hc 0 (0 : PhaseSpace n)).norm
  simpa only [zero_mul,add_zero,Complex.norm_exp,← Complex.ofReal_pow,
    ← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.ofReal_re] using ha

theorem weightG_int (hh : 0 < h) : Integrable (weightG (n := n) h) :=
  gaussian_int (temp_pos hh)

theorem exp_weight_int (hh : 0 < h) (K : ℝ) :
    Integrable (fun x : PhaseSpace n => weightG h x * Real.exp (K * ‖x‖)) := by
  let b := temp h / 2
  have hb : 0 < b := half_pos (temp_pos hh)
  refine ((gaussian_int hb).mul_const (Real.exp (K^2 / (4*b)))).mono'
    ((weightG_continuous h).mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [weightG,Real.norm_of_nonneg (by positivity),← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have he : temp h = 2*b := (mul_div_cancel₀ _ two_ne_zero).symm
  rw [he,← sub_le_iff_le_add',le_div_iff₀ (by positivity : (0:ℝ) < 4*b)]
  nlinarith [sq_nonneg (2*b*‖x‖-K)]

end QG.Approximation
