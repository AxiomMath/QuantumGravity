import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledConvolution
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderWaveBudget

/-! Rescaled Fourier estimates on the actual projected configuration flux
and the inverse time-block term of the configuration remainder. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private weightedCut_memLp from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

/-- The order-`2*m` rescaled cylindrical norm after dividing by the
bracket at the shifted physical frequency. -/
def carrierDividedRescaledNorm (ε Q : ℝ) (m : ℕ) (f : CylinderL2) : ℝ≥0∞ :=
  eLpNorm (cylinderRescaledMode ε m (carrierDividedMode Q (fun l k => f (l,k))))
    2 phaseFrequencyMeasure

/-- The Fourier L¹ price for a multiplier acting on the divided norm. -/
def carrierDividedCoefficientPrice (ε Q : ℝ) (m : ℕ) (a : CylinderL1) : ℝ≥0∞ :=
  ENNReal.ofReal (3 * (2 : ℝ) ^ m) *
    eLpNorm (fun p => (bracket (shiftedFrequency Q p.1 p.2) : ℂ) *
      cylinderRescaledMode ε m (fun l k => a (l,k)) p) 1 phaseFrequencyMeasure

private theorem measurable_cylinderL2Density (f : CylinderL2) (l : ℤ) :
    Measurable (fun k => f (l,k)) :=
  (Lp.stronglyMeasurable f).measurable.comp (measurable_const.prodMk measurable_id)

private theorem carrierDividedRescaledNorm_add_le (ε Q : ℝ) (m : ℕ) (f g : CylinderL2) :
    carrierDividedRescaledNorm ε Q m (f + g) ≤
      carrierDividedRescaledNorm ε Q m f + carrierDividedRescaledNorm ε Q m g := by
  unfold carrierDividedRescaledNorm
  refine (eLpNorm_congr_ae ((Lp.coeFn_add f g).mono fun p hp => ?_)).le.trans
    (eLpNorm_add_le (by norm_num))
  simp only [cylinderRescaledMode, carrierDividedMode, hp, Pi.add_apply, mul_add]

private theorem carrierDividedRescaledNorm_neg (ε Q : ℝ) (m : ℕ) (f : CylinderL2) :
    carrierDividedRescaledNorm ε Q m (-f) = carrierDividedRescaledNorm ε Q m f := by
  unfold carrierDividedRescaledNorm
  refine (eLpNorm_congr_ae ((Lp.coeFn_neg f).mono fun p hp => ?_)).trans
    (eLpNorm_neg _ _ _)
  simp only [cylinderRescaledMode, carrierDividedMode, hp, Pi.neg_apply, mul_neg]

theorem carrierDividedRescaledNorm_cut_le (ε Q : ℝ) (m n : ℕ) (f : CylinderL2) :
    carrierDividedRescaledNorm ε Q m (cylinderCut n f) ≤ carrierDividedRescaledNorm ε Q m f := by
  unfold carrierDividedRescaledNorm
  apply eLpNorm_mono_ae (cylinderRescaledMode_measurable ε m
    (carrierDividedMode_measurable Q (measurable_cylinderL2Density (cylinderCut n f)))).aestronglyMeasurable
  filter_upwards [cylinderCut_ae n f] with p hp
  classical
  by_cases h : p ∈ cylinderCutSet n
  · simp [cylinderRescaledMode, carrierDividedMode, hp, h]
  · simp [cylinderRescaledMode, carrierDividedMode, hp, h]
    positivity

private theorem carrierDividedRescaledNorm_cut_lt_top {ε : ℝ} (hε : |ε| ≤ 1)
    (Q : ℝ) (m n : ℕ) (f : CylinderL2) : carrierDividedRescaledNorm ε Q m (cylinderCut n f) < ∞ := by
  unfold carrierDividedRescaledNorm
  refine (eLpNorm_mono (g := cylinderWeightedMode m (fun l k => cylinderCut n f (l,k)))
    (cylinderRescaledMode_measurable ε m
      (carrierDividedMode_measurable Q (measurable_cylinderL2Density (cylinderCut n f)))).aestronglyMeasurable
    ?_).trans_lt (weightedCut_memLp m n f)
  intro p
  let v := bracket (shiftedFrequency Q p.1 p.2)
  have hv : 1 ≤ v := QG.Geometry.one_le_bracket _
  have hε₂ : ε ^ 2 ≤ 1 := by nlinarith only [pow_le_pow_left₀ (abs_nonneg ε) hε 2, sq_abs ε]
  simp only [cylinderRescaledMode, carrierDividedMode, cylinderWeightedMode, norm_mul,
    Complex.norm_real, norm_inv, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2)^m),
    Real.norm_of_nonneg (by positivity : 0 ≤ (1 + (p.1 : ℝ)^2 + ‖p.2‖^2)^m)]
  rw [Real.norm_of_nonneg (show 0 ≤ v from zero_le_one.trans hv)]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · apply pow_le_pow_left₀ (by positivity)
    have he := mul_le_mul_of_nonneg_right hε₂ (sq_nonneg ‖p.2‖)
    linarith only [he]
  · exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hv)

theorem carrierDividedRescaledNorm_convolution_le (ε Q : ℝ) (m : ℕ)
    (a : CylinderL1) (f : CylinderL2) :
    carrierDividedRescaledNorm ε Q m (cylinderConvolution a f) ≤
      carrierDividedCoefficientPrice ε Q m a * carrierDividedRescaledNorm ε Q m f := by
  simpa only [carrierDividedRescaledNorm, carrierDividedCoefficientPrice, mul_assoc] using
    eLpNorm_cylinderRescaledMode_divided_convolution_le ε Q m a f

/-- The actual projected inverse time block has norm at most two in the
divided rescaled space under the stated Fourier multiplier smallness.
The cutoff need not be bounded in terms of the carrier. -/
theorem carrierDividedRescaledNorm_timeBlock_inverse_le {ε : ℝ} (hε : |ε| ≤ 1)
    (Q : ℝ) (m n : ℕ) (a : CylinderL1) (f : CylinderL2) (ha : ‖a‖ < 1)
    (hprice : carrierDividedCoefficientPrice ε Q m a ≤ 1 / 2) :
    carrierDividedRescaledNorm ε Q m (Ring.inverse (cylinderTimeBlock n a) (cylinderCut n f)) ≤
      2 * carrierDividedRescaledNorm ε Q m (cylinderCut n f) := by
  let P := cylinderCut n
  let u := Ring.inverse (cylinderTimeBlock n a) (P f)
  let N := carrierDividedRescaledNorm ε Q m
  let L := carrierDividedCoefficientPrice ε Q m a
  obtain ⟨hP, hB⟩ := cylinderTimeBlock_inverse_projected n a ha f
  have hu : u = P f + -(P (cylinderConvolution a u)) := by
    rw [cylinderTimeBlock_apply, hP] at hB
    exact eq_add_neg_of_add_eq hB
  have hC : N (P (cylinderConvolution a u)) ≤ L * N u :=
    (carrierDividedRescaledNorm_cut_le ε Q m n _).trans
      (carrierDividedRescaledNorm_convolution_le ε Q m a u)
  have h₁ : N u ≤ N (P f) + (1 / 2 : ℝ≥0∞) * N u := by
    calc
      N u ≤ N (P f) + N (P (cylinderConvolution a u)) := by
        simpa only [carrierDividedRescaledNorm_neg] using
          (le_of_eq (congrArg N hu)).trans
            (carrierDividedRescaledNorm_add_le ε Q m (P f) (-(P (cylinderConvolution a u))))
      _ ≤ _ := add_le_add le_rfl (hC.trans (mul_le_mul' hprice le_rfl))
  have hU : N u < ∞ := by
    rw [← show P u = u from hP]
    exact carrierDividedRescaledNorm_cut_lt_top hε Q m n u
  have hF : N (P f) < ∞ := carrierDividedRescaledNorm_cut_lt_top hε Q m n f
  have hReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hF.ne, ENNReal.mul_ne_top (by norm_num) hU.ne⟩) h₁
  rw [ENNReal.toReal_add hF.ne (ENNReal.mul_ne_top (by norm_num) hU.ne),
    ENNReal.toReal_mul, ENNReal.toReal_div] at hReal
  norm_num at hReal
  change N u ≤ 2 * N (P f)
  have hResult : (N u).toReal ≤ 2 * (N (P f)).toReal := by linarith
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hU.ne, ENNReal.ofReal_toReal hF.ne] using
    ENNReal.ofReal_le_ofReal hResult

/-- The divided rescaled price of the actual time-compression remainder in
the configuration equation, paid by the discarded acceleration in the same
negative norm. -/
theorem carrierDividedRescaledNorm_compression_defect_le {ε : ℝ} (hε : |ε| ≤ 1)
    (Q : ℝ) (m n : ℕ) (a : CylinderL1) (f : CylinderL2) (ha : ‖a‖ < 1)
    (hprice : carrierDividedCoefficientPrice ε Q m a ≤ 1 / 2) :
    let P := cylinderCut n
    carrierDividedRescaledNorm ε Q m
      (Ring.inverse (cylinderTimeBlock n a) (P (f + cylinderConvolution a f)) - P f) ≤
      2 * (carrierDividedCoefficientPrice ε Q m a *
        carrierDividedRescaledNorm ε Q m (f - P f)) := by
  dsimp only
  rw [cylinderTimeBlock_inverse_undivided_sub_cut n a ha]
  exact (carrierDividedRescaledNorm_timeBlock_inverse_le hε Q m n a _ ha hprice).trans
    (mul_le_mul_right ((carrierDividedRescaledNorm_cut_le ε Q m n _).trans
      (carrierDividedRescaledNorm_convolution_le ε Q m a (f - cylinderCut n f))) _)

/-- The actual principal flux takes one rescaled Fourier L¹ coefficient
price and the rescaled L² norm of the reached compatible rate. -/
theorem eLpNorm_cylinderConfigurationFlux_le {c : Constants} (P : ReducedTaylorData c)
    (s n : ℕ) (ε : ℝ) (m : ℕ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (j : ReducedComponent) (i : Axis) (b : Index) :
    let A := normalizedCylinderCoefficient s
      (coefficientTail P s (configurationSources s n a u) (.inl (i,b)))
    let V := cylinderCut n (u (.inr (b,j)))
    eLpNorm (cylinderRescaledMode ε m (fun l k => cylinderConfigurationFlux P s n a u j i b (l,k)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal ((2 : ℝ)^m) *
      (eLpNorm (cylinderRescaledMode ε m (fun l k => A (l,k))) 1 phaseFrequencyMeasure *
        eLpNorm (cylinderRescaledMode ε m (fun l k => V (l,k))) 2 phaseFrequencyMeasure) :=
  eLpNorm_cylinderRescaledMode_convolution_le ε m _ _

private theorem carrierDividedRescaledNorm_sum_le {ι : Type*} (ε Q : ℝ) (m : ℕ)
    (J : Finset ι) (f : ι → CylinderL2) :
    carrierDividedRescaledNorm ε Q m (∑ i ∈ J, f i) ≤
      ∑ i ∈ J, carrierDividedRescaledNorm ε Q m (f i) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, carrierDividedRescaledNorm]
    have he : cylinderRescaledMode ε m (carrierDividedMode Q (fun l k => (0 : CylinderL2) (l,k)))
        =ᵐ[phaseFrequencyMeasure] 0 :=
      (Lp.coeFn_zero ℂ 2 phaseFrequencyMeasure).mono fun p hp => by
        simp only [cylinderRescaledMode, carrierDividedMode, hp, Pi.zero_apply, mul_zero]
    rw [eLpNorm_congr_ae he, eLpNorm_zero]
  | insert i J hi hJ =>
    simp only [Finset.sum_insert hi]
    exact (carrierDividedRescaledNorm_add_le ε Q m _ _).trans (add_le_add le_rfl hJ)

set_option maxHeartbeats 1400000 in
/-- The actual remainder keeps the three distinct inputs to the signed
configuration estimate: differentiated principal coefficients, the
quadratic rate terms, and the inverse time-block error. -/
theorem carrierDividedRescaledNorm_configurationRemainder_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n : ℕ) (hs : 0 < s)
    {ε : ℝ} (hε : |ε| ≤ 1) (Q : ℝ) (m : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
    (hMass : ‖cylinderMassSource M s (configurationSources s n a u)‖ < 1)
    (hprice : carrierDividedCoefficientPrice ε Q m
      (cylinderMassSource M s (configurationSources s n a u)) ≤ 1 / 2) :
    let A := configurationSources s n a u
    let Pₙ := cylinderCut n
    let V (b : Index) := Pₙ (u (.inr (b,j)))
    let D (i : Axis) (b : Index) := normalizedCylinderCoefficientDerivative s hs Q i
      (coefficientTail P s A (.inl (i,b)))
    let L (k l : ReducedRate) := accelerationToCylinder s
      (applyCoefficient P s A (.inr (j,k,l))
        (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)))
    let Aₘ := cylinderMassSource M s A
    let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
    let N := carrierDividedRescaledNorm ε Q m
    N (cylinderConfigurationRemainder P M s n Q a u j) ≤
      (∑ i : Axis, ∑ b : Index, carrierDividedCoefficientPrice ε Q m (D i b) * N (V b)) +
      (∑ k : ReducedRate, ∑ l : ReducedRate, N (L k l)) +
      2 * (carrierDividedCoefficientPrice ε Q m Aₘ * N (f - Pₙ f)) := by
  let Pₙ := cylinderCut n
  let A := configurationSources s n a u
  let V (b : Index) := Pₙ (u (.inr (b,j)))
  let D (i : Axis) (b : Index) := normalizedCylinderCoefficientDerivative s hs Q i
    (coefficientTail P s A (.inl (i,b)))
  let L (k l : ReducedRate) := applyCoefficient P s A (.inr (j,k,l))
    (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
  let Aₘ := cylinderMassSource M s A
  let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
  let N := carrierDividedRescaledNorm ε Q m
  let d := Ring.inverse (cylinderTimeBlock n Aₘ) (Pₙ (f + cylinderConvolution Aₘ f)) - Pₙ f
  let S := ∑ i : Axis, ∑ b : Index, Pₙ (cylinderConvolution (D i b) (V b))
  let T := ∑ k : ReducedRate, ∑ l : ReducedRate, Pₙ (accelerationToCylinder s (L k l))
  have hR : cylinderConfigurationRemainder P M s n Q a u j = (-S + T) + d := by
    rw [cylinderConfigurationRemainder, cylinderCompressedWaveForcing_eq_divergence P M s n hs Q a u j]
    simp only [cylinderConfigurationFlux, Finset.sum_sub_distrib, map_sum, S, T, d, A, D, V, L,
      cylinderCompressedField, cylinderBeforeDivision, Fin.cases_zero, Pₙ, f, Aₘ]
    abel
  have hS : N S ≤ ∑ i : Axis, ∑ b : Index, carrierDividedCoefficientPrice ε Q m (D i b) * N (V b) := by
    apply (carrierDividedRescaledNorm_sum_le ε Q m _ _).trans
    apply Finset.sum_le_sum
    intro i _
    apply (carrierDividedRescaledNorm_sum_le ε Q m _ _).trans
    apply Finset.sum_le_sum
    intro b _
    exact (carrierDividedRescaledNorm_cut_le ε Q m n _).trans
      (carrierDividedRescaledNorm_convolution_le ε Q m _ _)
  have hT : N T ≤ ∑ k : ReducedRate, ∑ l : ReducedRate, N (accelerationToCylinder s (L k l)) := by
    apply (carrierDividedRescaledNorm_sum_le ε Q m _ _).trans
    apply Finset.sum_le_sum
    intro k _
    apply (carrierDividedRescaledNorm_sum_le ε Q m _ _).trans
    exact Finset.sum_le_sum fun l _ => carrierDividedRescaledNorm_cut_le ε Q m n _
  have hD := carrierDividedRescaledNorm_compression_defect_le hε Q m n Aₘ f hMass hprice
  rw [hR]
  refine (carrierDividedRescaledNorm_add_le ε Q m (-S + T) d).trans (add_le_add ?_ hD)
  exact (carrierDividedRescaledNorm_add_le ε Q m (-S) T).trans
    (add_le_add ((carrierDividedRescaledNorm_neg ε Q m S).le.trans hS) hT)

end QG.Scalar.Geometry.AuxiliaryPrice
