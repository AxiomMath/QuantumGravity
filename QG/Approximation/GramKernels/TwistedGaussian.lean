import QG.Approximation.GramKernels.GaussianWeight

/-! The scalar Gaussian convolution at fixed resultant. Translating to the midpoint removes the constant part of the symplectic phase. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

variable {n : ℕ} {h : ℝ} {V : ActivePlane} {c : Constants} {H : Hilbert}

def twisted (h : ℝ) (w r a : PhaseSpace n) :=
  (weightG h a : ℂ) * weightG h (a-w+r) * phase h (⟪quarter (w+r),a⟫_ℝ + ⟪quarter w,r⟫_ℝ)

def halfWay (w r : PhaseSpace n) := (2:ℝ)⁻¹ • (w-r)

theorem halfWay_add (w r t : PhaseSpace n) :
    t + halfWay w r - w + r = t - halfWay w r := by
  unfold halfWay
  module

theorem halfWay_phase (w r t : PhaseSpace n) :
    ⟪quarter (w+r),t + halfWay w r⟫_ℝ + ⟪quarter w,r⟫_ℝ = ⟪quarter (w+r),t⟫_ℝ := by
  rw [halfWay,inner_add_right,real_inner_smul_right,inner_sub_right,map_add,
    inner_add_left,inner_add_left _ _ w,inner_add_left _ _ r,quarter_diag,quarter_diag,quarter_skew r w]
  ring

theorem halfWay_sq (w r t : PhaseSpace n) :
    ‖t + halfWay w r‖^2 + ‖t - halfWay w r‖^2 = 2 * ‖t‖^2 + ‖w-r‖^2/2 := by
  rw [parallelogram_law_with_norm ℝ,halfWay,norm_smul,Real.norm_of_nonneg (by norm_num)]
  ring

theorem twisted_shift (h : ℝ) (w r t : PhaseSpace n) :
    twisted h w r (t + halfWay w r) =
      Complex.exp (-(temp h : ℂ) * (‖w-r‖ : ℂ)^2 / 2) *
      Complex.exp (-(2*temp h : ℂ) * (‖t‖ : ℂ)^2 +
        (-2 * Complex.I * temp h) * ⟪quarter (w+r),t⟫_ℝ) := by
  have he := congrArg Complex.ofReal (halfWay_sq w r t)
  push_cast at he
  rw [twisted,halfWay_add,halfWay_phase,weightG_cast,weightG_cast,phase_temp,
    ← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  linear_combination -(temp h : ℂ) * he

end QG.Approximation
