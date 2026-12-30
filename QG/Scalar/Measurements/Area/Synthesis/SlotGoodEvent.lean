import QG.Scalar.Measurements.Area.Synthesis.SlotJetBounds

/-! A single deterministic list of Gaussian bounds supplies all of the
good-event pointwise premises for the physical slot construction. -/

noncomputable section

open Filter MeasureTheory Set Finset QG.ScalarModel QG.Boson QG.Recognition

namespace QG.Scalar.Measurements.Area.Synthesis

def slotOrdinaryRadius (R : ℝ) : ℝ := Real.exp (-7*R/10)
def slotMarkedRadius (U R : ℝ) : ℝ := Real.exp (-7*(U^16*R)/10)
def slotLinearEnvelope (A R : ℝ) : ℝ := A*slotOrdinaryRadius R/2 + A^2*slotOrdinaryRadius R
def slotHessianEnvelope (A H R : ℝ) : ℝ := A*slotOrdinaryRadius R*H
def slotMarkedEnvelope (A H d U R : ℝ) : ℝ :=
  A*slotMarkedRadius U R/2 +
    (A^2*slotMarkedRadius U R + (d*(2*A)*(A*slotMarkedRadius U R)+slotMarkedRadius U R)*H)

/-- Pure real inequalities used to absorb the finite-coordinate
Gaussian bounds. (H) bounds the inverse Planck constant. -/
structure SlotJetEnvelope (A H d U R : ℝ) : Prop where
  centre : d*(2*A)*slotLinearEnvelope A R+(d*(2*A))^2*slotHessianEnvelope A H R/2 ≤ Real.exp (-R/2)
  slope : d*(slotLinearEnvelope A R + d*(2*A)*slotHessianEnvelope A H R) ≤ 1/2
  hessian : d^2*slotHessianEnvelope A H R ≤ 1/2
  marked : slotMarkedEnvelope A H d U R ≤ Real.exp (-(U^16*R)/2)
  mixed : A*slotMarkedRadius U R*H ≤ Real.exp (-(U^16*R)/2)
  principal : slotHessianEnvelope A H R ≤ 2
  fit : 2*A*Real.exp (-U^5) ≤ Real.exp (-U^4)
  slots : 2*A+1 ≤ Real.exp U

private theorem slot_real_norm_scaled_le {x d H h : ℝ} (hh : 0 < h)
    (hH : h⁻¹ ≤ H) (hd : |x| ≤ d) : |x/h| ≤ d*H := by
  rw [abs_div, abs_of_pos hh, div_eq_mul_inv]
  exact mul_le_mul hd hH (inv_nonneg.mpr hh.le) ((abs_nonneg _).trans hd)

private theorem slot_imaginary_norm_le {x L d : ℝ} (hL : 1 ≤ L) (hd : |x| ≤ d) :
    ‖Complex.I * ((x / L : ℝ) : ℂ)‖ ≤ d := by
  have hL₀ : 0 < L := by linarith only [hL]
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hL₀]
  exact (div_le_self (abs_nonneg _) hL).trans hd

private theorem slot_abs_sum_products_le {ι : Type} [Fintype ι] (a b : ι → ℝ)
    {P Q : ℝ} (hP : 0 ≤ P) (ha : ∀ i, |a i| ≤ P) (hb : ∀ i, |b i| ≤ Q) :
    |∑ i, a i * b i| ≤ (Fintype.card ι : ℝ)*P*Q := by
  have h := norm_sum_le univ (fun i => a i * b i)
  simp only [Real.norm_eq_abs, abs_mul] at h
  refine h.trans ((sum_le_sum (g := fun _ => P*Q) fun i _ =>
    mul_le_mul (ha i) (hb i) (abs_nonneg _) hP).trans_eq ?_)
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

namespace SlotJetData

variable {ι : Type} [Fintype ι] {k n : ℕ}

def whiteSlot (J : SlotJetData ι k n) (b : WhiteBasis) (y : ℕ → ℝ) (i : Fin k) :=
  slotComplexWhite b (J.exteriorReal i) (J.exteriorImag i) y

def whiteTarget (J : SlotJetData ι k n) (b : WhiteBasis) :=
  slotComplexWhite b J.targetReal J.targetImag

def principalJet (J : SlotJetData ι k n) (b : WhiteBasis) (L hbar : ℝ)
    (y : ℕ → ℝ) (i : Fin k) (m : Fin n) : ℂ :=
  SlotCoordinateData.imaginaryRead L hbar (whiteLinear b (J.principal i m) y)

theorem goodJets_of_finite_event (J : SlotJetData ι k n) (b : WhiteBasis)
    {U R L hbar A H : ℝ} (hL : 1 ≤ L) (hhbar : 0 < hbar) (hA : 0 ≤ A)
    (hH : hbar⁻¹ ≤ H) (hEnv : SlotJetEnvelope A H (Fintype.card ι) U R)
    (hCancellation : J.WickCancellation hbar)
    (hTrace : ∀ i m, |J.ordinary.markedTrace J.centre (J.first i m) (J.firstTiny i m)| ≤ slotMarkedRadius U R)
    (G : Set (ℕ → ℝ)) (hGood : ∀ y ∈ G,
      (∀ t, |whiteLinear b (J.linearLabels hbar t) y| ≤ A*linearRadii U R t) ∧
      (∀ t, |(J.wickLabels t).quadraticPart.random b y| ≤ A^2*wickRadii U R t)) :
    ∀ᵐ y ∂Gaussian.law, y ∈ G →
      SlotGoodJets U R L (2*A+1) (J.ordinary.exponent b L hbar y) (whiteVariables b J.centre y)
        J.first J.second (J.whiteSlot b y) J.coeff (J.principalJet b L hbar y) (J.whiteTarget b y) := by
  have hL₀ : 0 < L := by linarith only [hL]
  let E := J.ordinary
  have hSlope : ∀ i m, ∀ᵐ y ∂Gaussian.law,
      (E.exponent b L hbar y).slope (whiteVariables b J.centre y) (J.first i m) =
      ((whiteLinear b (E.realValue (J.first i m)) y / 2 : ℝ) : ℂ) +
        Complex.I * (((((J.firstWick i m).quadraticPart.random b y) +
          ((∑ j, whiteLinear b (J.centre j) y * whiteLinear b (J.firstTiny i m j) y) +
            E.markedTrace J.centre (J.first i m) (J.firstTiny i m)) / hbar) / L : ℝ) : ℂ) :=
    fun i m => E.marked_slope_ae b hL₀ hhbar J.centre (J.first i m) (J.firstTiny i m)
      (J.firstWick i m) (hCancellation i m)
  have hOwn : ∀ i m, ∀ᵐ y ∂Gaussian.law,
      (E.exponent b L hbar y).hessian (J.first i m) (J.second i m) - J.principalJet b L hbar y i m =
        SlotCoordinateData.imaginaryRead L hbar (whiteLinear b (J.linearLabels hbar (.own i m)) y) := by
    intro i m
    filter_upwards [E.exponent_hessian_ae b L hbar (J.first i m) (J.second i m),
      whiteLinear_sub_ae b (E.hessianValue (J.first i m) (J.second i m)) (J.principal i m)] with y hy hSub
    rw [hy, principalJet, SlotCoordinateData.imaginaryRead_sub]
    exact congrArg (SlotCoordinateData.imaginaryRead L hbar) hSub.symm
  have hOff : ∀ i m j p (e : Bool), ∀ᵐ y ∂Gaussian.law,
      (E.exponent b L hbar y).hessian (J.first i m) (if e then J.second j p else J.first j p) =
        SlotCoordinateData.imaginaryRead L hbar
          (whiteLinear b (E.hessianValue (J.first i m) (if e then J.second j p else J.first j p)) y) :=
    fun i m j p e => E.exponent_hessian_ae b L hbar _ _
  have hFit : ∀ i, ∀ᵐ y ∂Gaussian.law,
      reconstructedSlot L (J.whiteSlot b y) J.coeff (J.principalJet b L hbar y) i - J.whiteTarget b y =
        slotComplexWhite b (J.reconstructionReal hbar i) (J.reconstructionImag hbar i) y :=
    fun i => slot_reconstruction_residual_ae b hL₀ hhbar J.exteriorReal J.exteriorImag
      J.targetReal J.targetImag J.principal J.coeff i
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hSlope i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hOwn i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun m => ae_all_iff.mpr fun j =>
        ae_all_iff.mpr fun p => ae_all_iff.mpr (hOff i m j p),
    ae_all_iff.mpr hFit] with y hSlopeY hOwnY hOffY hFitY hyG
  obtain ⟨hLin, hWick⟩ := hGood y hyG
  have hCentre (i : ι) : |whiteVariables b J.centre y i| ≤ 2*A := by
    simpa only [whiteVariables, linearLabels, linearRadii, mul_comm A 2] using hLin (.centre i)
  have hLC (i : ι) : ‖E.linearCoeff b L y i‖ ≤ slotLinearEnvelope A R := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (hLin (.real i)) (by norm_num)
    · exact slot_imaginary_norm_le hL (hWick (.ordinary i))
  have hHC (i j : ι) : ‖E.hessianCoeff b L hbar y i j‖ ≤ slotHessianEnvelope A H R :=
    SlotCoordinateData.imaginaryRead_norm_le hL hhbar hH (hLin (.hessian i j))
  obtain ⟨hFn, hGn, hQn⟩ := E.exponent_entry_bounds b L hbar y (whiteVariables b J.centre y)
    (show 0 ≤ 2*A by positivity)
    hCentre hLC hHC
  have hTarget : ‖J.whiteTarget b y‖ ≤ 2*A := by
    refine (slotComplexWhite_norm_le b J.targetReal J.targetImag y).trans ?_
    have hR : |whiteLinear b J.targetReal y| ≤ A := by simpa [linearLabels, linearRadii] using hLin (.target false)
    have hI : |whiteLinear b J.targetImag y| ≤ A := by simpa [linearLabels, linearRadii] using hLin (.target true)
    linarith only [hR, hI]
  have hFitB (i : Fin k) :
      ‖reconstructedSlot L (J.whiteSlot b y) J.coeff (J.principalJet b L hbar y) i -
        J.whiteTarget b y‖ ≤ Real.exp (-U^4) := by
    rw [hFitY i]
    refine (slotComplexWhite_norm_le _ _ _ _).trans (le_trans ?_ hEnv.fit)
    have hR : |whiteLinear b (J.reconstructionReal hbar i) y| ≤ A*Real.exp (-U^5) := by
      simpa [linearLabels, linearRadii] using hLin (.fit i false)
    have hI : |whiteLinear b (J.reconstructionImag hbar i) y| ≤ A*Real.exp (-U^5) := by
      simpa [linearLabels, linearRadii] using hLin (.fit i true)
    linarith only [hR, hI]
  refine ⟨hGn.trans hEnv.slope, hQn.trans hEnv.hessian, hFn.trans hEnv.centre, ?_, ?_, ?_, ?_, ?_,
    hTarget.trans (by linarith), hFitB⟩
  · intro i m
    exact (SlotCoordinateData.imaginaryRead_norm_le hL hhbar hH (hLin (.principal i m))).trans hEnv.principal
  · intro i m
    rw [hSlopeY i m]
    apply le_trans _ hEnv.marked
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (hLin (.firstReal i m)) (by norm_num)
    · apply slot_imaginary_norm_le hL
      refine (abs_add_le _ _).trans (add_le_add (hWick (.first i m)) ?_)
      apply slot_real_norm_scaled_le hhbar hH
      refine (abs_add_le _ _).trans (add_le_add ?_ (hTrace i m))
      exact slot_abs_sum_products_le (fun j => whiteLinear b (J.centre j) y)
        (fun j => whiteLinear b (J.firstTiny i m j) y) (by positivity) hCentre
        (fun j => hLin (.firstTiny i m j))
  · intro i m
    rw [hOwnY i m]
    exact (SlotCoordinateData.imaginaryRead_norm_le hL hhbar hH (hLin (.own i m))).trans hEnv.mixed
  · intro i m j p hne e
    rw [hOffY i m j p e]
    refine (SlotCoordinateData.imaginaryRead_norm_le hL hhbar hH ?_).trans hEnv.mixed
    simpa only [linearLabels, ite_eq_right hne, linearRadii, slotMarkedRadius] using hLin (.off i m j p e)
  · intro i
    refine (norm_le_insert' _ (J.whiteTarget b y)).trans ?_
    have hf := (hFitB i).trans (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg (U^2)]))
    linarith only [hf, hTarget]

end SlotJetData

end QG.Scalar.Measurements.Area.Synthesis
