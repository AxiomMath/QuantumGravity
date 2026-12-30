import QG.Approximation.GramKernels.TwistedGaussian

/-! Factor the integral into the two vacuum Gaussians and a single dimension constant. Its value cancels at displacement zero. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

variable {n : ℕ} {h : ℝ} {V : ActivePlane} {c : Constants} {H : Hilbert}

def gVolume (h : ℝ) (n : ℕ) :=
  ((Real.pi : ℂ) / (2*temp h)) ^ ((Module.finrank ℝ (PhaseSpace n) : ℂ) / 2)

theorem phase_gain (hh : 0 < h) (x : PhaseSpace n) :
    (-2 * Complex.I * (temp h : ℂ))^2 * (‖quarter x‖ : ℂ)^2 / (4 * (2*temp h)) =
      -(temp h : ℂ) * (‖x‖ : ℂ)^2 / 2 := by
  have ht : (temp h : ℂ) ≠ 0 := by exact_mod_cast (temp_pos hh).ne'
  rw [quarter_norm,mul_pow, mul_pow,Complex.I_sq]
  field_simp
  ring

theorem twisted_integral (hh : 0 < h) (w r : PhaseSpace n) :
    ∫ a, twisted h w r a = (weightG h w : ℂ) * weightG h r * gVolume h n := by
  have ht : 0 < (2*(temp h : ℂ)).re := by
    simp
    exact temp_pos hh
  rw [← integral_add_right_eq_self _ (halfWay w r)]
  simp_rw [twisted_shift]
  rw [integral_const_mul,GaussianFourier.integral_cexp_neg_mul_sq_norm_add ht,
    phase_gain hh,weightG_cast,weightG_cast]
  have he := congrArg Complex.ofReal (parallelogram_law_with_norm ℝ w r)
  push_cast at he
  rw [mul_comm (_ ^ (_ : ℂ)),← mul_assoc,← Complex.exp_add,← Complex.exp_add]
  apply congrArg (· * gVolume h n)
  congr 1
  linear_combination -(temp h : ℂ) / 2 * he

end QG.Approximation
