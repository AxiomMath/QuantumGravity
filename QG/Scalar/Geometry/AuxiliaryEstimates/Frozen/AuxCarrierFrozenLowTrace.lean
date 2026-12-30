import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenTransverseRows

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private modeSourceNorm_frozenTransverse_le from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenTransverseRows
open private cutDensity_measurable cylinder_ae_of_sections from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private cylinderCutDerivative_density_section from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialTransverseTrace
open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix
open private abs_realEnvelopeMode_le from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices

set_option maxHeartbeats 4500000 in
theorem exists_reached_transverseDiagonal_and_lifted_le_of_frozen_split :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ), 1 ≤ Q →
    ∀ (n : ℕ) (b : Axis), b ≠ 2 →
    ∀ (f : ModeDensity) (g w v : CylinderL2) {B H : ℝ}, 0 ≤ B → 0 ≤ H →
    (∀ l, Measurable (f l)) →
    (∀ l, (fun ξ => g (l,ξ)) =ᵐ[volume] phaseModeDerivative Q b f l) →
    v = cylinderCut n g + cylinderCutDerivative Q n b w →
    modeSourceNorm 3 1 f ≤ ENNReal.ofReal B →
    eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n w (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal H →
    ∀ p : Space3 × ℝ,
      let W (u : CylinderL2) (q : Space3 × ℝ) := (cylinderCutReadout n 0 q.2 q.1 u).re
      let d := cylinderCutDerivative Q n b v
      |W d p| ≤ K*(B+(ε^10)⁻¹*H) ∧
      |Q⁻¹ * envelopeLiftedD Q (W d) p| ≤ K*(B+(ε^10)⁻¹*H) := by
  obtain ⟨A,hA,hEntrance⟩ := exists_cylinderCutReadout_lowSpatialRatePrices_of_entrance
  obtain ⟨J,hJ,hJet⟩ := exists_cylinderCutReadout_liftedMixedJets_le_of_orderTen
  let K := max A J
  refine ⟨K,hA.trans (le_max_left _ _),?_⟩
  intro ε hε hε₁ Q hQ n b hb f g w v B H hB hH hf hg hv hBf hHw p W d
  obtain ⟨hg',hgB⟩ := modeSourceNorm_frozenTransverse_le Q b hb g f hf hg 2
  let G : ModeDensity := fun l ξ => cylinderCut n g (l,ξ)
  have hG : ∀ l, Measurable (G l) := cutDensity_measurable n g
  have hG₂ : modeSourceNorm 2 1 G ≤ ENNReal.ofReal B :=
    (modeSourceNorm_cylinderCut_le_of_ae 2 n g _ hg').trans (hgB.trans hBf)
  let D := cylinderCutDerivative 0 n b
  let F := phaseModeDerivative 0 b G
  have hF₁ : modeSourceNorm 1 1 F ≤ ENNReal.ofReal B :=
    (by simpa using modeSourceNorm_phaseModeDerivative_le 0 b 1 hG :
      modeSourceNorm 1 1 F ≤ modeSourceNorm 2 1 G).trans hG₂
  have hD : ⇑(D g) =ᵐ[phaseFrequencyMeasure] fun p => F p.1 p.2 := by
    apply cylinder_ae_of_sections (Lp.stronglyMeasurable (D g)).measurable
      (measurable_from_prod_countable_right (phaseModeDerivative_measurable 0 b hG))
    have hp : cylinderCut n (D g) = D g := cylinderCut_cutDerivative _ _ _ _
    intro l
    change (fun ξ => D g (l,ξ)) =ᵐ[volume] F l
    rw [← hp]
    exact cylinderCutDerivative_density_section 0 n b g l
  have hFirst := hEntrance Q hQ n (D g) F hB hD hF₁ p
  have hSecond := (hJet hε hε₁ Q hQ n w hH hHw p).2.2 b b
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hFirst' : |Q⁻¹ * envelopeLiftedD Q (W (D g)) p| ≤ A*B := by
    rw [show W (D g) = (fun q => (cylinderCutReadout n 0 q.2 q.1 (D g)).re) from rfl,
      envelopeLiftedD_cylinderCutReadout,abs_mul,abs_of_nonneg (inv_nonneg.mpr hQpos.le),← div_eq_inv_mul]
    exact (div_le_iff₀ hQpos).mpr (hFirst.2.2.trans_eq (by ring))
  have hd : d = D g + D (D w) := by
    dsimp only [d,D]
    rw [hv,cylinderCutDerivative_transverse_eq_ordinary Q n b hb,map_add,
      cylinderCutDerivative_cut_input,cylinderCutDerivative_transverse_eq_ordinary Q n b hb]
  have hBound : A*B+J*(ε^10)⁻¹*H ≤ K*(B+(ε^10)⁻¹*H) := by
    rw [mul_add K,mul_assoc J]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  constructor
  · rw [hd]
    change |(cylinderCutReadout n 0 p.2 p.1 (D g + D (D w))).re| ≤ _
    rw [map_add,Complex.add_re]
    exact ((abs_add_le _ _).trans (add_le_add hFirst.1 hSecond.1)).trans hBound
  · rw [hd]
    change |Q⁻¹ * envelopeLiftedD Q
      (fun q => (cylinderCutReadout n 0 q.2 q.1 (D g + D (D w))).re) p| ≤ _
    rw [envelopeLiftedD_cylinderCutReadout,(cylinderCutDerivative Q n 2).map_add,
      (cylinderCutReadout n 0 p.2 p.1).map_add,Complex.add_re,mul_add]
    have h₁ : |Q⁻¹ * (cylinderCutReadout n 0 p.2 p.1
        (cylinderCutDerivative Q n 2 (D g))).re| ≤ A*B := by
      simpa only [W,envelopeLiftedD_cylinderCutReadout] using hFirst'
    have h₂ : |Q⁻¹ * (cylinderCutReadout n 0 p.2 p.1
        (cylinderCutDerivative Q n 2 (D (D w)))).re| ≤ J*(ε^10)⁻¹*H := by
      simpa only [envelopeLiftedD_cylinderCutReadout] using hSecond.2
    exact ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans hBound

end QG.Scalar.Geometry.AuxiliaryPrice
