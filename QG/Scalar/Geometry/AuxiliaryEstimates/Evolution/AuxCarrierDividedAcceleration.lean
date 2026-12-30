import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedRateJets
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

/-! The actual divided acceleration loses no shifted derivative. This
also prices the odd envelope columns of the compressed velocity rate. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private measurable_cylinderL2Density carrierDividedRescaledNorm_add_le
  carrierDividedRescaledNorm_sum_le from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices
open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private accelerationToCylinder_cutToRate from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderDivergence

private theorem carrierDividedRescaledNorm_smul (ε Q : ℝ) (r : ℕ)
    (z : ℂ) (v : CylinderL2) :
    carrierDividedRescaledNorm ε Q r (z • v) = ‖z‖ₑ * carrierDividedRescaledNorm ε Q r v := by
  unfold carrierDividedRescaledNorm
  rw [← eLpNorm_const_smul]
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_smul z v] with p hp
  simp only [cylinderRescaledMode, carrierDividedMode, hp, Pi.smul_apply, smul_eq_mul]
  ring

/-- A projected lifted derivative is bounded from the rescaled order-`2*r`
rate space to the shifted divided space of the same order, with constant one. -/
theorem carrierDividedRescaledNorm_cutDerivative_le (ε Q : ℝ) (r n : ℕ)
    (i : Axis) (v : CylinderL2) :
    carrierDividedRescaledNorm ε Q r (cylinderCutDerivative Q n i v) ≤
      carrierRescaledNorm ε r (fun l k => v (l,k)) := by
  let d := cylinderCutDerivative Q n i v
  refine eLpNorm_mono_ae ((cylinderRescaledMode_measurable ε r
    (carrierDividedMode_measurable Q (measurable_cylinderL2Density d))).aestronglyMeasurable) ?_
  filter_upwards [cylinderCutDerivative_ae Q n i v] with p hp
  have hbr : 0 < bracket (shiftedFrequency Q p.1 p.2) :=
    QG.Geometry.bracket_pos (shiftedFrequency Q p.1 p.2)
  have hmult : ‖auxModeMultiplier Q i p.1 p.2‖ ≤ bracket (shiftedFrequency Q p.1 p.2) :=
    (norm_auxModeMultiplier_le Q i p.1 p.2).trans (Real.le_sqrt_of_sq_le (by linarith))
  simp only [cylinderRescaledMode, carrierDividedMode, norm_mul, norm_inv, Complex.norm_real]
  rw [Real.norm_of_nonneg hbr.le]
  change _ * (_ * ‖d p‖) ≤ _
  rw [hp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases hcut : p ∈ cylinderCutSet n
  · rw [Set.indicator_of_mem hcut, norm_mul, ← mul_assoc, ← div_eq_inv_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hbr).mpr hmult)
  · rw [Set.indicator_of_notMem hcut, norm_zero, mul_zero]
    exact norm_nonneg _

/-- The full reached acceleration is controlled in the shifted divided
Fourier norm by the high attained rates, the actual divided coefficient
prices, and the divided norms of the quadratic sources. The outer cutoff
is absent, so this also prices the input of the time-block inverse. -/
theorem carrierDividedRescaledNorm_reducedAcceleration_le {c : Constants}
    (P : ReducedTaylorData c) (s n : ℕ) (ε Q : ℝ) (r : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent) :
    let A := configurationSources s n a u
    let C (i : Axis) (b : Index) := normalizedCylinderCoefficient s
      (coefficientTail P s A (.inl (i,b)))
    let L (k l : ReducedRate) := accelerationToCylinder s
      (applyCoefficient P s A (.inr (j,k,l))
        (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)))
    let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
    carrierDividedRescaledNorm ε Q r f ≤
      (∑ i : Axis, ∑ b : Index,
        (‖(reducedPrincipal 0 i b : ℂ)‖ₑ + carrierDividedCoefficientPrice ε Q r (C i b)) *
          carrierRescaledNorm ε r (fun l k => u (.inr (b,j)) (l,k))) +
      ∑ k : ReducedRate, ∑ l : ReducedRate, carrierDividedRescaledNorm ε Q r (L k l) := by
  intro A C L f
  let D (i : Axis) (b : Index) := cylinderCutDerivative Q n i (u (.inr (b,j)))
  let T (i : Axis) (b : Index) :=
    (reducedPrincipal 0 i b : ℂ) • D i b + cylinderConvolution (C i b) (D i b)
  let N := carrierDividedRescaledNorm ε Q r
  have hT (i : Axis) (b : Index) :
      accelerationToCylinder s (applyCoefficient P s A (.inl (i,b))
        (sourceRateDerivative s n Q u i (b,j))) = T i b := by
    simp only [applyCoefficient, map_add, map_smul, accelerationToCylinder_multiplyCoefficient,
      sourceRateDerivative, accelerationToCylinder_cutToRate, cylinderCut_cutDerivative]
    rfl
  have hf : f = (∑ i, ∑ b, T i b) + ∑ k, ∑ l, L k l := by
    simp only [f, cylinderReducedAcceleration, map_add, map_sum]
    simp only [hT, L, A]
  rw [hf]
  refine (carrierDividedRescaledNorm_add_le ε Q r _ _).trans (add_le_add ?_ ?_)
  · refine (carrierDividedRescaledNorm_sum_le ε Q r _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (carrierDividedRescaledNorm_sum_le ε Q r _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    change N (T i b) ≤ _
    have hD := carrierDividedRescaledNorm_cutDerivative_le ε Q r n i (u (.inr (b,j)))
    refine (carrierDividedRescaledNorm_add_le ε Q r _ _).trans ?_
    rw [carrierDividedRescaledNorm_smul, add_mul]
    exact add_le_add (mul_le_mul_right hD _)
      ((carrierDividedRescaledNorm_convolution_le ε Q r _ _).trans (mul_le_mul_right hD _))
  · exact (carrierDividedRescaledNorm_sum_le ε Q r _ _).trans (Finset.sum_le_sum fun k _ =>
      carrierDividedRescaledNorm_sum_le ε Q r _ _)

/-- The compressed velocity column through envelope order `2*r−1` uses
one shifted-frequency factor and the divided price of the attained
unprojected acceleration. -/
theorem eLpNorm_compressedVelocityEnvelopeJet_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : |ε| ≤ 1) (Q : ℝ) {r d : ℕ} (hd : d+1 ≤ 2*r)
    (I : Fin d → Option Index) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (j : ReducedComponent)
    (hm : ‖cylinderMassSource M s (configurationSources s n a u)‖ < 1)
    (hprice : carrierDividedCoefficientPrice ε Q r
      (cylinderMassSource M s (configurationSources s n a u)) ≤ 1/2) :
    let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
    let v := cylinderCompressedField P M s n Q a u (.inr (0,j))
    eLpNorm (fun p : PhaseFrequency =>
      cylinderEnvelopeDifferentiated ε I (fun l k => v (l,k)) p.1 p.2) 2 phaseFrequencyMeasure ≤
      (3 * ENNReal.ofReal (1 + ε⁻¹ + |Q|)) * carrierDividedRescaledNorm ε Q r f := by
  intro f v
  refine (eLpNorm_cylinderEnvelopeDifferentiated_le_divided hε Q hd I v).trans ?_
  rw [mul_comm (3 : ℝ≥0∞), mul_assoc]
  exact mul_le_mul_right
    (carrierDividedRescaledNorm_compressedVelocityDerivative_le P M s n hε₁ Q r a u j hm hprice) _

end QG.Scalar.Geometry.AuxiliaryPrice
