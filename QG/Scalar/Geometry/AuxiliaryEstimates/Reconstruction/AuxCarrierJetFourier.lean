import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierCylinderParseval
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierEnvelopeSobolev
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderConvolution

/-! Identify finite physical envelope profiles with the Fourier
representatives of the rescaled cylindrical energy. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private scaledMode_memLp_two from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxPhysicalLp

private local instance carrierJetFourierPeriod : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩

private theorem fourier_carrierPhase (l : ℤ) (t : ℝ) :
    fourier l (t : CarrierPhase) = cis ((l : ℝ) * t) := by
  rw [fourier_coe_apply, cis]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- On a finite angular support, the physical circle reconstruction agrees
pointwise with the zero-carrier envelope synthesis. -/
theorem carrierPhaseReadout_coe_eq_evalMode (J : Finset ℤ) (f : ModeDensity)
    (hJ : ∀ l ∉ J, f l = 0) (t : ℝ) (x : Space3) :
    carrierPhaseReadout J f (t : CarrierPhase) x = evalMode 0 f t x := by
  rw [carrierPhaseReadout, evalMode, tsum_eq_sum (s := J)]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [auxFourierMode_eq_phase_mul, auxFourierMode_eq_phase_mul, fourier_carrierPhase]
    simp only [zero_mul, add_zero, mul_zero, show cis 0 = 1 by simp [cis], one_mul]
    ring
  · intro l hl
    simp only [auxFourierMode, hJ l hl, Pi.zero_apply, mul_zero, integral_zero]

/-- At a translated phase, the same finite-support reconstruction is the
modulated physical profile used in the reduced equation. -/
theorem carrierPhaseReadout_coe_eq_evalMode_shifted (J : Finset ℤ) (f : ModeDensity)
    (hJ : ∀ l ∉ J, f l = 0) (Q t : ℝ) (x : Space3) :
    carrierPhaseReadout J f ((t + Q * x 2 : ℝ) : CarrierPhase) x = evalMode Q f t x := by
  rw [carrierPhaseReadout_coe_eq_evalMode J f hJ]
  simp only [evalMode, auxFourierMode, zero_mul, add_zero]

private theorem continuous_auxFourierMode_zero (f : ModeDensity) (l : ℤ)
    (hf : Integrable (f l) volume) :
    Continuous (fun x => auxFourierMode 0 f 0 x l) := by
  simp only [auxFourierMode_eq_phase_mul, zero_mul, add_zero, mul_zero,
    show cis 0 = 1 by simp [cis], one_mul]
  refine continuous_of_dominated (fun x => ?_) (fun x => ?_) hf.norm (.of_forall fun k => ?_)
  · have h : Continuous (fun k : Space3 => cis ⟪k,x⟫_ℝ) := by unfold cis; fun_prop
    exact h.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · exact .of_forall fun k => by simp [cis, Complex.norm_exp_I_mul_ofReal]
  · have h : Continuous (fun x : Space3 => cis ⟪k,x⟫_ℝ) := by unfold cis; fun_prop
    exact h.mul continuous_const

theorem continuous_carrierPhaseReadout (J : Finset ℤ) (f : ModeDensity)
    (h₁ : ∀ i ∈ J, Integrable (f i) volume) :
    Continuous (fun p : CarrierPhase × Space3 => carrierPhaseReadout J f p.1 p.2) := by
  unfold carrierPhaseReadout
  apply continuous_finsetSum
  intro l hl
  exact (continuous_const.mul ((continuous_auxFourierMode_zero f l (h₁ l hl)).comp continuous_snd)).mul
    ((map_continuous (fourier l)).comp continuous_fst)

private theorem eLpNorm_two_sq_lintegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
  rw [← ENNReal.rpow_natCast, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf,
    eLpNorm', ← ENNReal.rpow_mul]
  rw [show (1 / (2 : ℝ≥0∞).toReal) * (↑(2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  apply lintegral_congr
  intro x
  rw [ENNReal.toReal_ofNat, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.rpow_natCast]
  norm_num

/-- Plancherel in the actual product measure, phrased in extended L²
norms for direct use with the cylindrical Sobolev estimate. -/
theorem eLpNorm_carrierPhaseReadout_eq (J : Finset ℤ) (f : ModeDensity)
    (hJ : ∀ l ∉ J, f l = 0) (hm : ∀ l, Measurable (f l))
    (h₁ : ∀ l ∈ J, Integrable (f l) volume) (h₂ : ∀ l ∈ J, MemLp (f l) 2 volume) :
    eLpNorm (fun p : CarrierPhase × Space3 => carrierPhaseReadout J f p.1 p.2) 2
      (carrierPhaseProbability.prod volume) =
      eLpNorm (fun p : PhaseFrequency => f p.1 p.2) 2 phaseFrequencyMeasure := by
  let F (p : CarrierPhase × Space3) := carrierPhaseReadout J f p.1 p.2
  have hF : Continuous F := continuous_carrierPhaseReadout J f h₁
  have hMeas : Measurable (fun p : PhaseFrequency => f p.1 p.2) :=
    measurable_from_prod_countable_right hm
  let P := carrierPhaseProbability
  have hPhys : (∫⁻ p, ENNReal.ofReal (‖F p‖ ^ 2) ∂(P.prod volume)) =
      ∑ l ∈ J, ∫⁻ k, ENNReal.ofReal (‖f l k‖ ^ 2) ∂volume := by
    have hFM : Measurable (fun p => ENNReal.ofReal (‖F p‖ ^ 2)) :=
      (hF.norm.pow 2).measurable.ennreal_ofReal
    rw [lintegral_prod_symm' _ hFM]
    have hPhase (x : Space3) :
        (∫⁻ θ, ENNReal.ofReal (‖F (θ,x)‖ ^ 2) ∂P) =
          ∑ l ∈ J, ENNReal.ofReal (‖(auxFourierNormalization : ℂ) * auxFourierMode 0 f 0 x l‖ ^ 2) := by
      have hc : Continuous (fun θ => ‖F (θ,x)‖ ^ 2) :=
        ((hF.comp (continuous_id.prodMk continuous_const)).norm).pow 2
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (.of_forall fun θ => sq_nonneg ‖F (θ,x)‖)]
      rw [show (∫ θ, ‖F (θ,x)‖ ^ 2 ∂P) = _ from integral_carrierPhase_norm_sq_sum J
        (fun l => (auxFourierNormalization : ℂ) * auxFourierMode 0 f 0 x l)]
      exact ENNReal.ofReal_sum_of_nonneg fun l _ => sq_nonneg _
    simp_rw [hPhase]
    rw [lintegral_finsetSum]
    · apply Finset.sum_congr rfl
      intro l hl
      have hP := scaledMode_memLp_two 0 0 l (h₁ l hl) (h₂ l hl)
      rw [← eLpNorm_two_sq_lintegral volume hP.1.aestronglyMeasurable,
        ← eLpNorm_two_sq_lintegral volume (h₂ l hl).aestronglyMeasurable, hP.2]
    · intro l hl
      exact (((continuous_const.mul (continuous_auxFourierMode_zero f l (h₁ l hl))).norm.pow 2).measurable).ennreal_ofReal
  have hFourier : (∫⁻ p : PhaseFrequency, ENNReal.ofReal (‖f p.1 p.2‖ ^ 2) ∂phaseFrequencyMeasure) =
      ∑ l ∈ J, ∫⁻ k, ENNReal.ofReal (‖f l k‖ ^ 2) ∂volume := by
    have hM := hMeas.norm.pow_const 2
    unfold phaseFrequencyMeasure
    rw [lintegral_prod _ hM.ennreal_ofReal.aemeasurable, lintegral_count, tsum_eq_sum (s := J)]
    intro l hl
    simp [hJ l hl]
  apply le_antisymm <;> apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  all_goals
    simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    rw [eLpNorm_two_sq_lintegral _ hF.aestronglyMeasurable,
      eLpNorm_two_sq_lintegral _ hMeas.aestronglyMeasurable,
      hPhys, hFourier]

/-- The rescaled cylindrical Sobolev norm is exactly the sum of squares of
the physical finite-angular envelope jet norms. A slot may choose the
identity, so the sum includes the lower orders with their multiplicities. -/
theorem eLpNorm_cylinderRescaledMode_sq_eq_physical_jets (J : Finset ℤ)
    (ε : ℝ) (m : ℕ) (f : ModeDensity)
    (hJ : ∀ l ∉ J, f l = 0) (hm : ∀ l, Measurable (f l))
    (h₁ : ∀ (I : Fin (2*m) → Option Index) (l : ℤ), l ∈ J →
      Integrable (cylinderEnvelopeDifferentiated ε I f l) volume)
    (h₂ : ∀ (I : Fin (2*m) → Option Index) (l : ℤ), l ∈ J →
      MemLp (cylinderEnvelopeDifferentiated ε I f l) 2 volume) :
    eLpNorm (cylinderRescaledMode ε m f) 2 phaseFrequencyMeasure ^ 2 =
      ∑ I : Fin (2*m) → Option Index,
        eLpNorm (fun p : CarrierPhase × Space3 =>
          carrierPhaseReadout J (cylinderEnvelopeDifferentiated ε I f) p.1 p.2)
          2 (carrierPhaseProbability.prod volume) ^ 2 := by
  have hMeas : Measurable (fun p : PhaseFrequency => f p.1 p.2) :=
    measurable_from_prod_countable_right hm
  have hJet (I : Fin (2*m) → Option Index) :
      ∀ l ∉ J, cylinderEnvelopeDifferentiated ε I f l = 0 := by
    intro l hl
    funext k
    simp only [cylinderEnvelopeDifferentiated, hJ l hl, Pi.zero_apply, mul_zero]
  simp_rw [eLpNorm_carrierPhaseReadout_eq J _ (hJet _) (cylinderEnvelopeDifferentiated_measurable ε _ hm)
    (h₁ _) (h₂ _)]
  have hJetMeas (I : Fin (2*m) → Option Index) : Measurable
      (fun p : PhaseFrequency => cylinderEnvelopeDifferentiated ε I f p.1 p.2) :=
    measurable_from_prod_countable_right (cylinderEnvelopeDifferentiated_measurable ε I hm)
  simp_rw [eLpNorm_two_sq_lintegral phaseFrequencyMeasure (hJetMeas _).aestronglyMeasurable]
  rw [eLpNorm_two_sq_lintegral phaseFrequencyMeasure
    (cylinderRescaledMode_measurable ε m hm).aestronglyMeasurable]
  simp only [cylinderEnvelopeDifferentiated]
  rw [← lintegral_cylinderEnvelopeEnergyJet (2*m) ε hMeas]
  apply lintegral_congr
  intro p
  congr 1
  simp only [cylinderRescaledMode, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (1 + (p.1 : ℝ) ^ 2 + ε ^ 2 * ‖p.2‖ ^ 2) ^ m),
    mul_pow, ← pow_mul, Nat.mul_comm]

end QG.Scalar.Geometry.AuxiliaryPrice
