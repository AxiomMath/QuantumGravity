import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedTameProduct

/-! The shifted Bessel decomposition of a divided cylindrical density. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

private def carrierBracket (Q : ℝ) (p : PhaseFrequency) : ℝ :=
  bracket (shiftedFrequency Q p.1 p.2)

private theorem carrierBracket_one_le (Q : ℝ) (p : PhaseFrequency) : 1 ≤ carrierBracket Q p :=
  QG.Geometry.one_le_bracket _

private theorem carrierBracket_pos (Q : ℝ) (p : PhaseFrequency) : 0 < carrierBracket Q p :=
  QG.Geometry.bracket_pos _

private theorem carrierBracket_measurable (Q : ℝ) : Measurable (carrierBracket Q) := by
  apply measurable_from_prod_countable_right
  intro l
  apply Continuous.measurable
  unfold carrierBracket shiftedFrequency bracket
  fun_prop

private theorem carrierDerivativeSymbol_measurable (Q : ℝ) (i : Axis) :
    Measurable (fun p : PhaseFrequency => auxModeMultiplier Q i p.1 p.2) := by
  have he : (fun p : PhaseFrequency => auxModeMultiplier Q i p.1 p.2) =
      cylinderDerivativeDensity Q i (fun _ => 1) := by
    funext p
    simp only [cylinderDerivativeDensity, mul_one]
  rw [he]
  exact cylinderDerivativeDensity_measurable Q i measurable_const

private def carrierDividedNumerator (Q : ℝ) (i : Option Axis) (p : PhaseFrequency) : ℂ :=
  i.elim 1 (fun j => -auxModeMultiplier Q j p.1 p.2)

private theorem carrierDividedNumerator_norm_le (Q : ℝ) (i : Option Axis) (p : PhaseFrequency) :
    ‖carrierDividedNumerator Q i p‖ ≤ carrierBracket Q p := by
  cases i with
  | none => simpa [carrierDividedNumerator] using carrierBracket_one_le Q p
  | some i =>
    simp only [carrierDividedNumerator, Option.elim_some, norm_neg]
    exact (norm_auxModeMultiplier_le Q i p.1 p.2).trans (Real.le_sqrt_of_sq_le (by linarith))

private def carrierDividedSymbol (Q : ℝ) (i : Option Axis) (p : PhaseFrequency) : ℂ :=
  carrierDividedNumerator Q i p / ((carrierBracket Q p : ℂ)^2)

private theorem carrierDividedSymbol_measurable (Q : ℝ) (i : Option Axis) :
    Measurable (carrierDividedSymbol Q i) := by
  have hn : Measurable (carrierDividedNumerator Q i) := by
    cases i with
    | none => exact measurable_const
    | some i => exact (carrierDerivativeSymbol_measurable Q i).neg
  have hb : Measurable (fun p : PhaseFrequency => ((carrierBracket Q p : ℂ) ^ 2)) :=
    (Complex.continuous_ofReal.measurable.comp (carrierBracket_measurable Q)).pow_const _
  exact hn.div hb

private theorem carrierDividedSymbol_norm_le (Q : ℝ) (i : Option Axis) (p : PhaseFrequency) :
    ‖carrierDividedSymbol Q i p‖ ≤ (carrierBracket Q p)⁻¹ := by
  have hB := carrierBracket_pos Q p
  rw [carrierDividedSymbol, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hB.le]
  refine (div_le_div_of_nonneg_right (carrierDividedNumerator_norm_le Q i p) (sq_nonneg _)).trans_eq ?_
  field_simp

/-- Bounded cylindrical multiplier for one term of the Bessel decomposition.
The zero-order term is the inverse squared bracket. The derivative term uses
minus the corresponding physical derivative times that inverse. -/
def carrierDividedPart (Q : ℝ) (i : Option Axis) : CylinderL2 →L[ℂ] CylinderL2 :=
  cylinderMultiplier (carrierDividedSymbol_measurable Q i)
    (fun p => (carrierDividedSymbol_norm_le Q i p).trans (inv_le_one_of_one_le₀ (carrierBracket_one_le Q p)))

private theorem carrierDividedPart_ae (Q : ℝ) (i : Option Axis) (f : CylinderL2) :
    ⇑(carrierDividedPart Q i f) =ᵐ[phaseFrequencyMeasure] fun p => carrierDividedSymbol Q i p * f p :=
  cylinderMultiplier_ae _ _ _

private theorem carrierDividedPart_deriv_norm (Q : ℝ) (i : Axis) (p : PhaseFrequency) :
    ‖auxModeMultiplier Q i p.1 p.2 * carrierDividedSymbol Q (some i) p‖ ≤ 1 := by
  have hB := carrierBracket_pos Q p
  have hD : ‖auxModeMultiplier Q i p.1 p.2‖ ≤ carrierBracket Q p := by
    simpa [carrierDividedNumerator] using carrierDividedNumerator_norm_le Q (some i) p
  rw [norm_mul]
  exact (mul_le_mul hD (carrierDividedSymbol_norm_le Q (some i) p) (norm_nonneg _) hB.le).trans_eq
    (mul_inv_cancel₀ hB.ne')

/-- The derivative of the corresponding component is itself a bounded
cylindrical multiplier on the input density. -/
def carrierDividedPartDerivative (Q : ℝ) (i : Axis) : CylinderL2 →L[ℂ] CylinderL2 :=
  cylinderMultiplier ((carrierDerivativeSymbol_measurable Q i).mul (carrierDividedSymbol_measurable Q (some i)))
    (carrierDividedPart_deriv_norm Q i)

theorem carrierDividedPartDerivative_ae (Q : ℝ) (i : Axis) (f : CylinderL2) :
    ⇑(carrierDividedPartDerivative Q i f) =ᵐ[phaseFrequencyMeasure]
      cylinderDerivativeDensity Q i (carrierDividedPart Q (some i) f) := by
  filter_upwards [cylinderMultiplier_ae ((carrierDerivativeSymbol_measurable Q i).mul
    (carrierDividedSymbol_measurable Q (some i))) (carrierDividedPart_deriv_norm Q i) f,
    carrierDividedPart_ae Q (some i) f] with p hp hPart
  change carrierDividedPartDerivative Q i f p = _ at hp
  rw [hp, cylinderDerivativeDensity, hPart, Pi.mul_apply, mul_assoc]

/-- Each component has at most the divided norm of the original density.
The ordinary top factor can therefore be estimated at the same order. -/
theorem carrierRescaledNorm_dividedPart_le (ε Q : ℝ) (m : ℕ) (i : Option Axis) (f : CylinderL2) :
    carrierRescaledNorm ε m (fun l k => carrierDividedPart Q i f (l,k)) ≤
      carrierDividedRescaledNorm ε Q m f := by
  unfold carrierRescaledNorm carrierDividedRescaledNorm
  refine eLpNorm_mono_ae (cylinderRescaledMode_measurable ε m (f := fun l k => carrierDividedPart Q i f (l,k))
    (fun l => (Lp.stronglyMeasurable (carrierDividedPart Q i f)).measurable.comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_
  filter_upwards [carrierDividedPart_ae Q i f] with p hp
  simp only [cylinderRescaledMode, carrierDividedMode, hp, norm_mul, norm_inv, Complex.norm_real]
  change _ * (‖carrierDividedSymbol Q i p‖ * ‖f p‖) ≤ _ * (‖carrierBracket Q p‖⁻¹ * ‖f p‖)
  rw [Real.norm_of_nonneg (carrierBracket_pos Q p).le]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (carrierDividedSymbol_norm_le Q i p)
    (norm_nonneg _)) (norm_nonneg _)

private theorem carrierDividedSymbol_sum (Q : ℝ) (p : PhaseFrequency) :
    carrierDividedSymbol Q none p + (∑ i : Axis, auxModeMultiplier Q i p.1 p.2 *
      carrierDividedSymbol Q (some i) p) = 1 := by
  let k := shiftedFrequency Q p.1 p.2
  let B := (carrierBracket Q p : ℂ)
  have hB : B ≠ 0 := Complex.ofReal_ne_zero.mpr (carrierBracket_pos Q p).ne'
  have hBsq : B^2 = 1 + ∑ i : Axis, (k i : ℂ)^2 := by
    have hr : carrierBracket Q p ^ 2 = 1 + ∑ i : Axis, (k i)^2 := by
      rw [show carrierBracket Q p ^ 2 = 1 + ‖k‖^2 from QG.Geometry.bracket_sq k,
        EuclideanSpace.real_norm_sq_eq]
    change ((carrierBracket Q p : ℝ) : ℂ)^2 = _
    exact_mod_cast hr
  have hterm (i : Axis) : auxModeMultiplier Q i p.1 p.2 * carrierDividedSymbol Q (some i) p =
      (k i : ℂ)^2 / B^2 := by
    unfold carrierDividedSymbol carrierDividedNumerator
    rw [Option.elim_some, auxModeMultiplier_eq_shifted, ← mul_div_assoc]
    congr 1
    change Complex.I * (k i : ℂ) * -(Complex.I * (k i : ℂ)) = (k i : ℂ)^2
    calc
      _ = -(Complex.I^2) * (k i : ℂ)^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  simp only [hterm]
  change 1 / B^2 + (∑ i : Axis, (k i : ℂ)^2 / B^2) = 1
  rw [← Finset.sum_div, ← add_div, ← hBsq, div_self (pow_ne_zero _ hB)]

/-- Exact Bessel decomposition on the full cylinder, with no truncation at
cancellation between angular frequency and the physical third axis. -/
theorem carrierDividedPart_decompose (Q : ℝ) (f : CylinderL2) :
    carrierDividedPart Q none f + (∑ i : Axis, carrierDividedPartDerivative Q i f) = f := by
  let d (i : Axis) := carrierDividedPartDerivative Q i f
  have hSum (s : Finset Axis) : ⇑(∑ i ∈ s, d i) =ᵐ[phaseFrequencyMeasure]
      fun p => ∑ i ∈ s, d i p := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 phaseFrequencyMeasure
    | insert i s hi hs =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (d i) (∑ j ∈ s, d j), hs] with p hp hq
      rw [hp, Pi.add_apply, hq]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (carrierDividedPart Q none f) (∑ i : Axis, d i), hSum Finset.univ,
    carrierDividedPart_ae Q none f, ae_all_iff.mpr (fun i => carrierDividedPart_ae Q (some i) f),
    ae_all_iff.mpr (fun i => carrierDividedPartDerivative_ae Q i f)] with p hp hs h0 hi hd
  change (carrierDividedPart Q none f + ∑ i : Axis, d i) p = f p
  rw [hp, Pi.add_apply, hs, h0]
  have hterm (i : Axis) : d i p = (auxModeMultiplier Q i p.1 p.2 * carrierDividedSymbol Q (some i) p) * f p := by
    rw [hd i, cylinderDerivativeDensity, hi i, mul_assoc]
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← add_mul, carrierDividedSymbol_sum, one_mul]

open private modeConjugateSymmetric_congr from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality

/-- The real Fourier subspace is preserved by each shifted Bessel part. -/
theorem carrierDividedPart_conjugateSymmetric (Q : ℝ) (i : Option Axis) (f : CylinderL2)
    (hf : ModeConjugateSymmetric (fun l k => f (l,k))) :
    ModeConjugateSymmetric (fun l k => carrierDividedPart Q i f (l,k)) := by
  refine modeConjugateSymmetric_congr (cylinder_ae_section (carrierDividedPart_ae Q i f)) ?_
  intro l
  filter_upwards [hf l] with k hk
  have hneg : shiftedFrequency Q (-l) (-k) = -shiftedFrequency Q l k := by
    simp only [shiftedFrequency, Int.cast_neg, mul_neg, neg_smul, neg_add]
  have hB : carrierBracket Q (-l,-k) = carrierBracket Q (l,k) := by
    simp [carrierBracket, bracket, hneg, norm_neg]
  have hsym : carrierDividedSymbol Q i (-l,-k) = star (carrierDividedSymbol Q i (l,k)) := by
    cases i with
    | none => simp [carrierDividedSymbol, carrierDividedNumerator, hB]
    | some i =>
      simp only [carrierDividedSymbol, carrierDividedNumerator, Option.elim_some, hB,
        Complex.star_def, map_div₀, map_pow, Complex.conj_ofReal, map_neg, auxModeMultiplier_eq_shifted,
        map_mul, Complex.conj_I, hneg, PiLp.neg_apply, Complex.ofReal_neg]
      ring
  change carrierDividedSymbol Q i (-l,-k) * f (-l,-k) = star (carrierDividedSymbol Q i (l,k) * f (l,k))
  rw [hsym,hk,star_mul, mul_comm]

end QG.Scalar.Geometry.AuxiliaryPrice
