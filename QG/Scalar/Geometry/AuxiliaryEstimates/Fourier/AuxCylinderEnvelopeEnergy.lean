import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderEnvelopeLeibniz

/-! The rescaled ordinary cylindrical Sobolev energy is the exact sum
of the squared commuted columns, including the zeroth order terms. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The identity, angular and rescaled spatial ordinary multipliers.
The parameter rescales spatial derivatives only. -/
def cylinderEnvelopeEnergySymbol (ε : ℝ) (i : Option Index) (p : PhaseFrequency) : ℂ :=
  i.elim 1 (fun j => Fin.cases (cylinderEnvelopeSymbol 0 p)
    (fun a => (ε : ℂ) * cylinderEnvelopeSymbol a.succ p) j)

theorem sum_norm_sq_cylinderEnvelopeEnergySymbol (ε : ℝ) (p : PhaseFrequency) :
    (∑ i : Option Index, ‖cylinderEnvelopeEnergySymbol ε i p‖ ^ 2) =
      1 + (p.1 : ℝ) ^ 2 + ε ^ 2 * ‖p.2‖ ^ 2 := by
  rw [Fintype.sum_option, Fin.sum_univ_succ]
  have hangular : ‖cylinderEnvelopeSymbol 0 p‖ ^ 2 = (p.1 : ℝ) ^ 2 := by
    change ‖Complex.I * (p.1 : ℂ)‖ ^ 2 = _
    rw [show (p.1 : ℂ) = ((p.1 : ℝ) : ℂ) by norm_cast, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hspace (a : Axis) : ‖(ε : ℂ) * cylinderEnvelopeSymbol a.succ p‖ ^ 2 =
      ε ^ 2 * ‖p.2 a‖ ^ 2 := by
    change ‖(ε : ℂ) * auxModeMultiplier 0 a p.1 p.2‖ ^ 2 = _
    simp only [auxModeMultiplier, zero_mul, add_zero, norm_mul, Complex.norm_I, one_mul,
      mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [cylinderEnvelopeEnergySymbol, Option.elim_none, Option.elim_some, Fin.cases_zero,
    Fin.cases_succ, norm_one, one_pow, hangular, hspace]
  rw [← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2]
  ring

/-- The exact Fourier sum identity for order m. Every slot may select the
identity, so all lower derivatives occur with their Sobolev multiplicity. -/
theorem sum_norm_sq_cylinderEnvelopeEnergyJet (m : ℕ) (ε : ℝ)
    (p : PhaseFrequency) (z : ℂ) :
    (∑ I : Fin m → Option Index, ‖(∏ j, cylinderEnvelopeEnergySymbol ε (I j) p) * z‖ ^ 2) =
      (1 + (p.1 : ℝ) ^ 2 + ε ^ 2 * ‖p.2‖ ^ 2) ^ m * ‖z‖ ^ 2 := by
  simp only [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow, ← Finset.sum_mul,
    ← sum_norm_sq_cylinderEnvelopeEnergySymbol]
  congr 1
  rw [Finset.sum_pow']
  simp only [Fintype.piFinset_univ]

theorem cylinderEnvelopeEnergySymbol_measurable (ε : ℝ) (i : Option Index) :
    Measurable (cylinderEnvelopeEnergySymbol ε i) := by
  cases i with
  | none => exact measurable_const
  | some j =>
    induction j using Fin.cases with
    | zero => exact cylinderEnvelopeSymbol_measurable 0
    | succ a => exact measurable_const.mul (cylinderEnvelopeSymbol_measurable a.succ)

/-- The rescaled cylindrical Sobolev energy agrees with the sum of the
commuted L² energies over the original cylindrical frequency measure. -/
theorem lintegral_cylinderEnvelopeEnergyJet (m : ℕ) (ε : ℝ) {f : PhaseFrequency → ℂ}
    (hf : Measurable f) :
    (∫⁻ p, ENNReal.ofReal ((1 + (p.1 : ℝ) ^ 2 + ε ^ 2 * ‖p.2‖ ^ 2) ^ m * ‖f p‖ ^ 2)
      ∂phaseFrequencyMeasure) =
      ∑ I : Fin m → Option Index,
        ∫⁻ p, ENNReal.ofReal (‖(∏ j, cylinderEnvelopeEnergySymbol ε (I j) p) * f p‖ ^ 2)
          ∂phaseFrequencyMeasure := by
  let E (I : Fin m → Option Index) (p : PhaseFrequency) :=
    ‖(∏ j, cylinderEnvelopeEnergySymbol ε (I j) p) * f p‖ ^ 2
  have hE (I : Fin m → Option Index) : Measurable (ENNReal.ofReal ∘ E I) :=
    ENNReal.continuous_ofReal.measurable.comp
      (((Finset.measurable_prod _ fun j _ => cylinderEnvelopeEnergySymbol_measurable ε (I j)).mul
        hf).norm.pow_const 2)
  calc
    _ = ∫⁻ p, ∑ I : Fin m → Option Index, (ENNReal.ofReal ∘ E I) p ∂phaseFrequencyMeasure := by
      apply lintegral_congr
      intro p
      rw [← sum_norm_sq_cylinderEnvelopeEnergyJet m ε p (f p)]
      exact ENNReal.ofReal_sum_of_nonneg fun I _ => sq_nonneg _
    _ = _ := lintegral_finsetSum _ (fun I _ => hE I)

end QG.Scalar.Geometry.AuxiliaryPrice
