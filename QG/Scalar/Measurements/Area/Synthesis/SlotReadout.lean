import QG.Scalar.Measurements.Area.Synthesis.SlotCoordinates

/-! Gaussian readout of the marked cancellation and of the slot
reconstruction, with real labels for both parts of a complex slot. -/

noncomputable section

open Filter MeasureTheory Finset QG.ScalarModel QG.Boson QG.Recognition
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

namespace SlotCoordinateData

variable {ι : Type} [Fintype ι]

theorem exponent_hessian_centre_ae (E : SlotCoordinateData ι) (b : WhiteBasis) (L hbar : ℝ)
    (u : ι → realFrameSpace) (r : ι → ℝ) :
    ∀ᵐ y ∂Gaussian.law,
      (E.exponent b L hbar y).hessian (whiteVariables b u y) r =
        imaginaryRead L hbar (∑ i, whiteLinear b (u i) y * whiteLinear b (E.hessianRow r i) y) := by
  filter_upwards [E.hessianRow_ae b r] with y hy
  simp only [exponent_hessian, whiteVariables, hy, hessianCoeff, imaginaryRead,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, mul_sum, sum_div]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem marked_slope_ae (E : SlotCoordinateData ι) (b : WhiteBasis)
    {L hbar : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    (u : ι → realFrameSpace) (r : ι → ℝ) (tiny : ι → realFrameSpace) (residual : WickForm)
    (hB : ∀ x y : realFrameSpace, residual.B x y - (∑ i, r i * (E.wickLinear i).B x y) =
      ∑ i, (1/hbar) *
        ((⟪u i,x⟫_ℝ * ⟪E.hessianRow r i - tiny i,y⟫_ℝ +
          ⟪E.hessianRow r i - tiny i,x⟫_ℝ * ⟪u i,y⟫_ℝ) / 2)) :
    ∀ᵐ y ∂Gaussian.law,
      (E.exponent b L hbar y).slope (whiteVariables b u y) r =
        ((whiteLinear b (E.realValue r) y / 2 : ℝ) : ℂ) +
        Complex.I * (((residual.quadraticPart.random b y +
          ((∑ i, whiteLinear b (u i) y * whiteLinear b (tiny i) y) +
            E.markedTrace u r tiny) / hbar) / L : ℝ) : ℂ) := by
  filter_upwards [E.exponent_linear_ae b L hbar r, E.exponent_hessian_centre_ae b L hbar u r,
    E.marked_wick_ae b u r tiny residual hB] with y hLinear hHessian hWick
  rw [AffineQuadratic.slope, add_apply, hLinear, hHessian, imaginaryRead]
  have hReal :
      (∑ i, r i * (E.wickLinear i).quadraticPart.random b y) +
        (∑ i, whiteLinear b (u i) y * whiteLinear b (E.hessianRow r i) y) / hbar =
      residual.quadraticPart.random b y +
        ((∑ i, whiteLinear b (u i) y * whiteLinear b (tiny i) y) +
          E.markedTrace u r tiny) / hbar := by
    simp only [mul_sub, sum_sub_distrib, sub_div] at hWick
    rw [add_div]
    linarith only [hWick]
  rw [← hReal, add_div, Complex.ofReal_add, mul_add, ← add_assoc]
  push_cast
  field_simp [hL.ne', hhbar.ne']

end SlotCoordinateData

def slotComplexWhite (b : WhiteBasis) (u v : realFrameSpace) (y : ℕ → ℝ) : ℂ :=
  (whiteLinear b u y : ℂ) + Complex.I * (whiteLinear b v y : ℂ)

theorem slotComplexWhite_norm_le (b : WhiteBasis) (u v : realFrameSpace) (y : ℕ → ℝ) :
    ‖slotComplexWhite b u v y‖ ≤ |whiteLinear b u y| + |whiteLinear b v y| := by
  simpa only [slotComplexWhite, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs] using norm_add_le (whiteLinear b u y : ℂ) (Complex.I * (whiteLinear b v y : ℂ))

theorem whiteMonomialCoordinate_complexWhite_ae (b : WhiteBasis) {f : Amp} (hf : Amplitude f) (r : ℝ) :
    ∀ᵐ y ∂Gaussian.law, whiteMonomialCoordinate b f hf r y =
      slotComplexWhite b (r⁻¹ • whiteImag f hf) ((-r⁻¹) • whiteReal f hf) y := by
  filter_upwards [whiteLinear_finset_smul_ae b (fun _ : Unit => whiteImag f hf) (fun _ => r⁻¹) univ,
    whiteLinear_finset_smul_ae b (fun _ : Unit => whiteReal f hf) (fun _ => -r⁻¹) univ] with y hI hR
  simp only [Fintype.sum_unique] at hI hR
  rw [whiteMonomialCoordinate, slotComplexWhite, hI, hR, div_eq_mul_inv]
  push_cast
  linear_combination (- (whiteLinear b (whiteImag f hf) y : ℂ) * (r : ℂ)⁻¹) * Complex.I_sq

private theorem slot_white_add_ae (b : WhiteBasis) (u v : realFrameSpace) :
    ∀ᵐ y ∂Gaussian.law, whiteLinear b (u + v) y = whiteLinear b u y + whiteLinear b v y := by
  rw [whiteLinear_add]
  exact Lp.coeFn_add _ _

theorem slot_reconstruction_residual_ae {k n : ℕ} (b : WhiteBasis)
    {L hbar : ℝ} (hL : 0 < L) (hhbar : 0 < hbar)
    (u v : Fin k → realFrameSpace) (targetR targetI : realFrameSpace)
    (p : Fin k → Fin n → realFrameSpace) (coeff : Fin k → Fin n → ℂ) (i : Fin k) :
    let errR := u i + (∑ j, ((coeff i j).re/hbar) • p i j) - targetR
    let errI := v i + (∑ j, ((coeff i j).im/hbar) • p i j) - targetI
    ∀ᵐ y ∂Gaussian.law,
      reconstructedSlot L (fun i => slotComplexWhite b (u i) (v i) y) coeff
        (fun i j => SlotCoordinateData.imaginaryRead L hbar (whiteLinear b (p i j) y)) i -
        slotComplexWhite b targetR targetI y = slotComplexWhite b errR errI y := by
  intro errR errI
  have hR : ∀ᵐ y ∂Gaussian.law, whiteLinear b errR y =
      whiteLinear b (u i) y + (∑ j, (coeff i j).re/hbar * whiteLinear b (p i j) y) -
        whiteLinear b targetR y := by
    filter_upwards [whiteLinear_sub_ae b (u i + ∑ j, ((coeff i j).re/hbar) • p i j) targetR,
      slot_white_add_ae b (u i) (∑ j, ((coeff i j).re/hbar) • p i j),
      whiteLinear_finset_smul_ae b (p i) (fun j => (coeff i j).re/hbar) univ] with y h₁ h₂ h₃
    dsimp only [errR]
    rw [h₁, h₂, h₃]
  have hI : ∀ᵐ y ∂Gaussian.law, whiteLinear b errI y =
      whiteLinear b (v i) y + (∑ j, (coeff i j).im/hbar * whiteLinear b (p i j) y) -
        whiteLinear b targetI y := by
    filter_upwards [whiteLinear_sub_ae b (v i + ∑ j, ((coeff i j).im/hbar) • p i j) targetI,
      slot_white_add_ae b (v i) (∑ j, ((coeff i j).im/hbar) • p i j),
      whiteLinear_finset_smul_ae b (p i) (fun j => (coeff i j).im/hbar) univ] with y h₁ h₂ h₃
    dsimp only [errI]
    rw [h₁, h₂, h₃]
  filter_upwards [hR, hI] with y hyR hyI
  unfold reconstructedSlot slotComplexWhite SlotCoordinateData.imaginaryRead
  rw [hyR, hyI]
  push_cast
  simp only [mul_add, mul_sub, mul_sum]
  have hTerm : ∀ j : Fin n,
      -Complex.I * (L : ℂ) * coeff i j * (Complex.I * (whiteLinear b (p i j) y / ((L : ℂ) * (hbar : ℂ)))) =
        (coeff i j).re / (hbar : ℂ) * whiteLinear b (p i j) y +
          Complex.I * ((coeff i j).im / (hbar : ℂ) * whiteLinear b (p i j) y) := by
    intro j
    calc
      _ = -(Complex.I * Complex.I) * coeff i j *
          ((L : ℂ) / ((L : ℂ) * (hbar : ℂ))) * (whiteLinear b (p i j) y : ℂ) := by ring
      _ = coeff i j / (hbar : ℂ) * (whiteLinear b (p i j) y : ℂ) := by
        rw [Complex.I_mul_I, neg_neg, one_mul]
        field_simp [hL.ne', hhbar.ne']
      _ = _ := by
        nth_rw 1 [← Complex.re_add_im (coeff i j)]
        ring
  simp_rw [hTerm, sum_add_distrib]
  ring

end QG.Scalar.Measurements.Area.Synthesis
