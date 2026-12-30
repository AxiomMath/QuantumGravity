import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialTransverseTrace
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUniformEntrancePrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierNormalizedCutoffJets

/-! The transverse rate and its trace term use the differentiated frozen
entrance and the reached increment as different summands. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private transverse_phaseModeDerivative cylinderCutDerivative_density_section from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialTransverseTrace
open private abs_realEnvelopeMode_le from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices
open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix
open private cutDensity_measurable cylinder_ae_of_sections from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

/-- A compatible transverse entrance rate spends one ordinary L¹ moment
of the configuration, with no loss in the carrier frequency. -/
private theorem modeSourceNorm_frozenTransverse_le
    (Q : ℝ) (b : Axis) (hb : b ≠ 2) (g : CylinderL2) (f : ModeDensity)
    (hf : ∀ l, Measurable (f l))
    (hg : ∀ l, (fun ξ => g (l,ξ)) =ᵐ[volume] phaseModeDerivative Q b f l)
    (r : ℕ) :
    (⇑g =ᵐ[phaseFrequencyMeasure] fun p => phaseModeDerivative 0 b f p.1 p.2) ∧
    modeSourceNorm r 1 (phaseModeDerivative 0 b f) ≤ modeSourceNorm (r+1) 1 f := by
  constructor
  · refine cylinder_ae_of_sections (Lp.stronglyMeasurable g).measurable
      (measurable_from_prod_countable_right (phaseModeDerivative_measurable 0 b hf)) ?_
    simpa only [transverse_phaseModeDerivative Q b hb] using hg
  · simpa using modeSourceNorm_phaseModeDerivative_le 0 b r hf

set_option maxHeartbeats 4200000 in
/-- Raw and lifted derivatives of the compatible transverse rate on
the actual cutoff orbit. The fixed entrance is measured in L¹ and
the evolving configuration increment in rescaled L². -/
theorem exists_reached_transverseRate_and_lifted_le_of_frozen_split :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ), 1 ≤ Q →
    ∀ (n : ℕ) (b : Axis), b ≠ 2 →
    ∀ (f : ModeDensity) (g w v : CylinderL2) {B H : ℝ}, 0 ≤ B → 0 ≤ H →
    (∀ l, Measurable (f l)) →
    (∀ l, (fun ξ => g (l,ξ)) =ᵐ[volume] phaseModeDerivative Q b f l) →
    v = cylinderCut n g + cylinderCutDerivative Q n b w →
    modeSourceNorm 2 1 f ≤ ENNReal.ofReal B →
    eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n w (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal H →
    ∀ p : Space3 × ℝ,
      |(cylinderCutReadout n 0 p.2 p.1 v).re| ≤ K*(B+(ε^10)⁻¹*H) ∧
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n 2 v)).re| ≤
        K*Q*(B+(ε^10)⁻¹*H) := by
  obtain ⟨A,hA,hEntrance⟩ := exists_cylinderCutReadout_lowSpatialRatePrices_of_entrance
  obtain ⟨J,hJ,hJet⟩ := exists_cylinderCutReadout_liftedMixedJets_le_of_orderTen
  let K := max A J
  refine ⟨K,hA.trans (le_max_left _ _),?_⟩
  intro ε hε hε₁ Q hQ n b hb f g w v B H hB hH hf hg hv hfB hwH p
  obtain ⟨hg',hgB⟩ := modeSourceNorm_frozenTransverse_le Q b hb g f hf hg 1
  have hEntrance := hEntrance Q hQ n g (phaseModeDerivative 0 b f) hB hg' (hgB.trans hfB) p
  have hIncrement := (hJet hε hε₁ Q hQ n w hH hwH p).2.1 b
  have hK (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) : A*X+J*Y ≤ K*(X+Y) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hY)
  rw [hv,cylinderCutDerivative_transverse_eq_ordinary Q n b hb]
  simp only [map_add, cylinderCutDerivative_cut_input, Complex.add_re]
  constructor
  · rw [show (cylinderCutReadout n 0 p.2 p.1 (cylinderCut n g)).re =
        (cylinderCutReadout n 0 p.2 p.1 g).re by
        rw [cylinderCutReadout_apply,cylinderCut_idem,← cylinderCutReadout_apply]]
    exact ((abs_add_le _ _).trans (add_le_add hEntrance.1 hIncrement.1)).trans (by
      rw [mul_assoc J]
      exact hK B _ hB (by positivity))
  · have hIncrement' :
        |(cylinderCutReadout n 0 p.2 p.1
          (cylinderCutDerivative Q n 2 (cylinderCutDerivative 0 n b w))).re| ≤
          Q * (J*(ε^10)⁻¹*H) := by
      have h : |Q⁻¹ * envelopeLiftedD Q (fun q => (cylinderCutReadout n 0 q.2 q.1
          (cylinderCutDerivative 0 n b w)).re) p| ≤ J*(ε^10)⁻¹*H := hIncrement.2
      rw [envelopeLiftedD_cylinderCutReadout] at h
      have hQpos : 0 < Q := zero_lt_one.trans_le hQ
      rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hQpos.le),← div_eq_inv_mul] at h
      exact ((div_le_iff₀ hQpos).mp h).trans_eq (by ring)
    refine ((abs_add_le _ _).trans (add_le_add hEntrance.2.2 hIncrement')).trans ?_
    calc
      A*Q*B + Q*(J*(ε^10)⁻¹*H) = Q*(A*B+J*((ε^10)⁻¹*H)) := by ring
      _ ≤ Q*(K*(B+(ε^10)⁻¹*H)) :=
        mul_le_mul_of_nonneg_left (hK B _ hB (by positivity)) (zero_le_one.trans hQ)
      _ = K*Q*(B+(ε^10)⁻¹*H) := by ring

set_option maxHeartbeats 4200000 in
/-- Ordinary derivative of the attained transverse diagonal row for
the lower-order phase mean. The projected entrance rate comes from
three ordinary L¹ configuration moments. -/
theorem exists_reached_spatialTransverseTrace_le_of_frozen_split :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ) (n : ℕ) (b i : Axis), b ≠ 2 →
    ∀ (f : ModeDensity) (g w v : CylinderL2) {B H : ℝ}, 0 ≤ B → 0 ≤ H →
    (∀ l, Measurable (f l)) →
    (∀ l, (fun ξ => g (l,ξ)) =ᵐ[volume] phaseModeDerivative Q b f l) →
    v = cylinderCut n g + cylinderCutDerivative Q n b w →
    modeSourceNorm 3 1 f ≤ ENNReal.ofReal B →
    eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n w (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal H →
    ∀ p : Space3 × ℝ,
      |envelopeLineD (fun q => (cylinderCutReadout n 0 q.2 q.1
        (cylinderCutDerivative Q n b v)).re) p i| ≤ K*(B+(ε^10)⁻¹*H) := by
  obtain ⟨J,hJ,hJet⟩ := exists_abs_spatialTransverseTrace_le_of_orderTen
  let N := ‖(auxFourierNormalization : ℂ)‖
  let K := max N J
  refine ⟨K,(norm_nonneg _).trans (le_max_left _ _),?_⟩
  intro ε hε hε₁ Q n b i hb f g w v B H hB hH hf hg hv hBf hHw p
  obtain ⟨hg',hgB⟩ := modeSourceNorm_frozenTransverse_le Q b hb g f hf hg 2
  let G : ModeDensity := fun l ξ => cylinderCut n g (l,ξ)
  have hG : ∀ l, Measurable (G l) := cutDensity_measurable n g
  have hG₂ : modeSourceNorm 2 1 G ≤ ENNReal.ofReal B :=
    (modeSourceNorm_cylinderCut_le_of_ae 2 n g _ hg').trans (hgB.trans hBf)
  let A := phaseModeDerivative 0 b G
  let D := phaseModeDerivative 0 i A
  have hAM := phaseModeDerivative_measurable 0 b hG
  have hDM := phaseModeDerivative_measurable 0 i hAM
  have hA₁ : modeSourceNorm 1 1 A ≤ ENNReal.ofReal B :=
    (by simpa using modeSourceNorm_phaseModeDerivative_le 0 b 1 hG :
      modeSourceNorm 1 1 A ≤ modeSourceNorm 2 1 G).trans hG₂
  have hD₀ : modeSourceNorm 0 1 D ≤ ENNReal.ofReal B :=
    (by simpa using modeSourceNorm_phaseModeDerivative_le 0 i 0 hAM :
      modeSourceNorm 0 1 D ≤ modeSourceNorm 1 1 A).trans hA₁
  have hFrozen : |(cylinderCutReadout n 0 p.2 p.1
      (cylinderCutDerivative 0 n i (cylinderCutDerivative Q n b g))).re| ≤ N*B := by
    rw [cylinderCutReadout_cutDerivative,cylinderCutDerivative_transverse_eq_ordinary Q n b hb]
    have hEq (l : ℤ) : phaseModeDerivative 0 i
        (fun l ξ => cylinderCut n (cylinderCutDerivative 0 n b g) (l,ξ)) l =ᵐ[volume] D l :=
      (cylinderCutDerivative_density_section 0 n b g l).mono (fun ξ hξ => by
        simp only [D, A, G, phaseModeDerivative] at hξ ⊢
        rw [hξ])
    rw [evalMode_congr_ae 0 p.2 p.1 hEq]
    apply abs_realEnvelopeMode_le p (mul_nonneg (norm_nonneg _) hB)
    have h := (evalMode_enorm_le 0 p.2 p.1 (fun l => (hDM l).aestronglyMeasurable)).trans
      (mul_le_mul_right hD₀ _)
    simpa only [N, ENNReal.ofReal_mul (norm_nonneg (auxFourierNormalization : ℂ)), ofReal_norm] using h
  have hReached := hJet hε hε₁ Q n b i hb w hH hHw p
  rw [envelopeLineD_cylinderCutReadout] at hReached ⊢
  rw [hv]
  simp only [map_add, cylinderCutDerivative_cut_input, Complex.add_re]
  refine ((abs_add_le _ _).trans (add_le_add hFrozen hReached)).trans ?_
  rw [mul_add K, mul_assoc J]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end QG.Scalar.Geometry.AuxiliaryPrice
