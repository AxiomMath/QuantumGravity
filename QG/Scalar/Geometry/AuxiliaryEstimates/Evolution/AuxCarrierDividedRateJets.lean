import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices

/-! An odd-order jet bound for the compressed velocity equation, using
the same shifted negative norm as the configuration equation. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private measurable_cylinderL2Density carrierDividedRescaledNorm_add_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices

/-- The two factors in the lifted derivative are the inverse spatial
rescaling and the carrier. The angular term occurs in the longitudinal
direction alone. -/
theorem phaseModeDerivative_eq_rescaledEnvelope {ε : ℝ} (hε : ε ≠ 0)
    (Q : ℝ) (i : Axis) (f : ModeDensity) :
    phaseModeDerivative Q i f = fun l k =>
      ((ε⁻¹ : ℝ) : ℂ) * cylinderEnvelopeDifferentiated ε
        (fun _ : Fin 1 => some i.succ) f l k +
      ((Q * kr i 2 : ℝ) : ℂ) * cylinderEnvelopeDifferentiated ε
        (fun _ : Fin 1 => some (0 : Index)) f l k := by
  funext l k
  simp only [phaseModeDerivative, cylinderEnvelopeDifferentiated, Fin.prod_univ_one,
    cylinderEnvelopeEnergySymbol, Option.elim_some, Fin.cases_succ, Fin.cases_zero,
    cylinderEnvelopeSymbol, auxModeMultiplier, zero_mul, add_zero, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_intCast]
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  field_simp

private theorem bracket_shiftedFrequency_le_rescaled {ε : ℝ} (hε : 0 < ε) (Q : ℝ)
    (p : PhaseFrequency) :
    bracket (shiftedFrequency Q p.1 p.2) ≤
      (1 + ε⁻¹ + |Q|) * Real.sqrt (1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2) := by
  let A : ℝ := Real.sqrt (1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hAsq : A^2 = 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2 := Real.sq_sqrt (by positivity)
  have hεk : 0 ≤ ε^2 * ‖p.2‖^2 := by positivity
  have h₁ : 1 ≤ A := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (p.1 : ℝ), hεk])
  have hl : |(p.1 : ℝ)| ≤ A := Real.le_sqrt_of_sq_le (by
    rw [sq_abs]
    nlinarith [hεk])
  have hk : ‖p.2‖ ≤ ε⁻¹ * A := by
    apply (le_inv_mul_iff₀ hε).mpr
    apply (sq_le_sq₀ (by positivity) hA).mp
    rw [mul_pow, hAsq]
    nlinarith [sq_nonneg (p.1 : ℝ)]
  let k := shiftedFrequency Q p.1 p.2
  have hB : bracket k ≤ 1 + ‖k‖ := Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [norm_nonneg k]⟩
  have hK : ‖k‖ ≤ ‖p.2‖ + |Q| * |(p.1 : ℝ)| := by
    unfold k shiftedFrequency
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, show ‖axis (2 : Axis)‖ = 1 by simp [axis], mul_one]
  exact hB.trans ((add_le_add le_rfl hK).trans
    ((add_le_add h₁ (add_le_add hk (mul_le_mul_of_nonneg_left hl (abs_nonneg _)))).trans_eq
      (by ring)))

/-- The order-`2*r` divided norm controls every ordinary envelope jet
through order `2*r−1`, with one explicit shifted-frequency price and
without an additional derivative estimate on the velocity. -/
theorem eLpNorm_cylinderEnvelopeDifferentiated_le_divided {ε : ℝ} (hε : 0 < ε)
    (Q : ℝ) {r d : ℕ} (hd : d+1 ≤ 2*r) (I : Fin d → Option Index) (v : CylinderL2) :
    eLpNorm (fun p : PhaseFrequency =>
      cylinderEnvelopeDifferentiated ε I (fun l k => v (l,k)) p.1 p.2) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (1 + ε⁻¹ + |Q|) * carrierDividedRescaledNorm ε Q r v := by
  let C : ℝ := 1 + ε⁻¹ + |Q|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let f : ModeDensity := fun l k => v (l,k)
  let D := cylinderRescaledMode ε r (carrierDividedMode Q f)
  have hCN : ‖C‖ₑ = ENNReal.ofReal C := by rw [← ofReal_norm, Real.norm_of_nonneg hC]
  change _ ≤ ENNReal.ofReal C * eLpNorm D 2 phaseFrequencyMeasure
  rw [← hCN, ← eLpNorm_const_smul]
  refine eLpNorm_mono (measurable_from_prod_countable_right
    (cylinderEnvelopeDifferentiated_measurable ε I
      (measurable_cylinderL2Density v))).aestronglyMeasurable fun p => ?_
  let A := Real.sqrt (1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2)
  have hεk : 0 ≤ ε^2 * ‖p.2‖^2 := by positivity
  have hA : 1 ≤ A := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (p.1 : ℝ), hεk])
  have hAsq : A^2 = 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2 := Real.sq_sqrt (by positivity)
  let B := bracket (shiftedFrequency Q p.1 p.2)
  have hB : 0 < B := zero_lt_one.trans_le (QG.Geometry.one_le_bracket _)
  have hj : ‖cylinderEnvelopeDifferentiated ε I f p.1 p.2‖ ≤ A^d * ‖f p.1 p.2‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    change ‖(∏ j, cylinderEnvelopeEnergySymbol ε (I j) p) * f p.1 p.2‖^2 ≤ _
    rw [mul_pow, ← pow_mul, Nat.mul_comm d, pow_mul, hAsq, ← sum_norm_sq_cylinderEnvelopeEnergyJet]
    exact Finset.single_le_sum (f := fun J : Fin d → Option Index =>
      ‖(∏ j, cylinderEnvelopeEnergySymbol ε (J j) p) * f p.1 p.2‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ I)
  change ‖cylinderEnvelopeDifferentiated ε I f p.1 p.2‖ ≤ ‖C • D p‖
  rw [norm_smul, Real.norm_of_nonneg hC]
  have hD : ‖D p‖ = A^(2*r) * (B⁻¹ * ‖f p.1 p.2‖) := by
    simp only [D, cylinderRescaledMode, carrierDividedMode, norm_mul, norm_inv, Complex.norm_real,
      ← hAsq, ← pow_mul, ← show B = bracket (shiftedFrequency Q p.1 p.2) from rfl,
      Real.norm_of_nonneg hB.le, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hA) _)]
  rw [hD]
  refine hj.trans ?_
  have hBA : B ≤ C*A := bracket_shiftedFrequency_le_rescaled hε Q p
  apply (mul_le_mul_iff_of_pos_right hB).mp
  calc
    (A^d * ‖f p.1 p.2‖) * B ≤ (A^d * ‖f p.1 p.2‖) * (C*A) :=
      mul_le_mul_of_nonneg_left hBA (by positivity)
    _ = C * A^(d+1) * ‖f p.1 p.2‖ := by rw [pow_succ]; ring
    _ ≤ C * A^(2*r) * ‖f p.1 p.2‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hd) hC) (norm_nonneg _)
    _ = (C * (A^(2*r) * (B⁻¹ * ‖f p.1 p.2‖))) * B := by field_simp

/-- In the same shifted divided norm, the attained compressed velocity
derivative costs at most three times the unprojected acceleration. -/
theorem carrierDividedRescaledNorm_compressedVelocityDerivative_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n : ℕ) {ε : ℝ}
    (hε : |ε| ≤ 1) (Q : ℝ) (r : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
    (hm : ‖cylinderMassSource M s (configurationSources s n a u)‖ < 1)
    (hprice : carrierDividedCoefficientPrice ε Q r
      (cylinderMassSource M s (configurationSources s n a u)) ≤ 1/2) :
    let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
    carrierDividedRescaledNorm ε Q r (cylinderCompressedField P M s n Q a u (.inr (0,j))) ≤
      3 * carrierDividedRescaledNorm ε Q r f := by
  intro f
  let A := cylinderMassSource M s (configurationSources s n a u)
  let N := carrierDividedRescaledNorm ε Q r
  let g := f + cylinderConvolution A f
  change N (Ring.inverse (cylinderTimeBlock n A) (cylinderCut n g)) ≤ 3 * N f
  refine (carrierDividedRescaledNorm_timeBlock_inverse_le hε Q r n A g hm hprice).trans ?_
  calc
    _ ≤ 2 * N g := mul_le_mul' le_rfl (carrierDividedRescaledNorm_cut_le ε Q r n g)
    _ ≤ 2 * (N f + carrierDividedCoefficientPrice ε Q r A * N f) :=
      mul_le_mul' le_rfl ((carrierDividedRescaledNorm_add_le ε Q r _ _).trans
        (add_le_add le_rfl (carrierDividedRescaledNorm_convolution_le ε Q r A f)))
    _ ≤ 2 * (N f + (1/2 : ℝ≥0∞) * N f) := mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' hprice le_rfl))
    _ = _ := by
      rw [mul_add, ← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
        ← two_add_one_eq_three, add_mul, one_mul]

end QG.Scalar.Geometry.AuxiliaryPrice
