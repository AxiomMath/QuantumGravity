import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenMixedOrdinaryJets
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierNormalizedCutoffJets

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes
open private abs_realEnvelopeMode_le from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices
open private weightedCut_memLp cutDensity_measurable from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

set_option maxHeartbeats 4500000 in
theorem exists_configuration_frozen_low_jets_le :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ), 1 ≤ Q →
    ∀ (s n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      (j : ReducedComponent) {B H : ℝ}, 0 ≤ B → 0 ≤ H →
    modeSourceNorm 2 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal B →
    eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n (u (.inl j)) (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal H →
    let z := sourceDensity s (configurationSources s n a u j)
    let C := K*(B+(ε^10)⁻¹*H)
    ∀ p : Space3 × ℝ,
      |realEnvelopeMode z p| ≤ C ∧
      (∀ i, |realEnvelopeMode (phaseModeDerivative 0 i z) p| ≤ C) ∧
      |Q⁻¹ * realEnvelopeMode (phaseModeDerivative Q 2 z) p| ≤ C ∧
      (∀ i b, |realEnvelopeMode (phaseModeDerivative 0 i (phaseModeDerivative 0 b z)) p| ≤ C) := by
  obtain ⟨J,hJ,hOrd⟩ := exists_realEnvelopeMode_ordinary_jets_le_of_orderTen
  obtain ⟨A,hA,hLift⟩ := exists_realEnvelopeMode_liftedMixedJets_le_of_orderTen
  obtain ⟨D,hD,hSecond⟩ := exists_configuration_ordinary_second_jet_le_of_frozen_split
  let N := ‖(auxFourierNormalization : ℂ)‖
  let K := max (2*N) (max J (max A D))
  have hN : 0 ≤ N := norm_nonneg _
  have hNK : N ≤ K := (by linarith only [hN] : N ≤ 2*N).trans (le_max_left _ _)
  have hAK : A ≤ K := (le_max_left A D).trans ((le_max_right J (max A D)).trans (le_max_right _ _))
  have hDK : D ≤ K := (le_max_right A D).trans ((le_max_right J (max A D)).trans (le_max_right _ _))
  have hJK : J ≤ K := (le_max_left J (max A D)).trans (le_max_right _ _)
  refine ⟨K,hN.trans hNK,?_⟩
  intro ε hε hε₁ Q hQ s n a u j B H hB hH hBf hHw z C p
  let f := sourceDensity s (a j)
  let w : ModeDensity := fun l ξ => cylinderCut n (u (.inl j)) (l,ξ)
  have hf := sourceDensity_measurable s (a j)
  have hw : ∀ l, Measurable (w l) := cutDensity_measurable n (u (.inl j))
  have hsum (l : ℤ) : z l =ᵐ[volume] (f+w) l := by
    filter_upwards [sourceDensity_add s (a j) (cylinderCutToSource s n (Or.inl rfl) (u (.inl j))) l,
      cylinderCutToSource_density s n (Or.inl rfl) (u (.inl j)) l] with ξ ha hw
    change sourceDensity s (a j + cylinderCutToSource s n (Or.inl rfl) (u (.inl j))) l ξ = f l ξ + w l ξ
    rw [ha,Pi.add_apply,Pi.add_apply,hw]
  have hw₂ : modeSourceNorm 2 1 w < ∞ :=
    (developedSource_prices_finite_of_cylinderL2 2 hw (weightedCut_memLp 4 n (u (.inl j)))).1
  have hf₀ : modeSourceNorm 0 1 f ≤ ENNReal.ofReal B :=
    (modeSourceNorm_order_mono (by decide : 0 ≤ 2) 1 _).trans hBf
  have hf₁ : modeSourceNorm 1 1 f ≤ ENNReal.ofReal B :=
    (modeSourceNorm_order_mono (by decide : 1 ≤ 2) 1 _).trans hBf
  have hw₀ : modeSourceNorm 0 1 w < ∞ :=
    (modeSourceNorm_order_mono (by decide : 0 ≤ 2) 1 _).trans_lt hw₂
  have hw₁ : modeSourceNorm 1 1 w < ∞ :=
    (modeSourceNorm_order_mono (by decide : 1 ≤ 2) 1 _).trans_lt hw₂
  have hRead {g : ModeDensity} {X : ℝ} (hX : 0 ≤ X) (hg : ∀ l, Measurable (g l))
      (hB : modeSourceNorm 0 1 g ≤ ENNReal.ofReal X) : |realEnvelopeMode g p| ≤ N*X := by
    apply abs_realEnvelopeMode_le p (mul_nonneg hN hX)
    have hh := (evalMode_enorm_le 0 p.2 p.1 (fun l => (hg l).aestronglyMeasurable)).trans
      (mul_le_mul_right hB _)
    simpa only [N, ENNReal.ofReal_mul (norm_nonneg (auxFourierNormalization : ℂ)), ofReal_norm] using hh
  have hAdd {f w z : ModeDensity} (hf : ∀ l, Measurable (f l)) (hw : ∀ l, Measurable (w l))
      (hF : modeSourceNorm 0 1 f < ∞) (hW : modeSourceNorm 0 1 w < ∞)
      (hZ : ∀ l, z l =ᵐ[volume] (f+w) l) :
      realEnvelopeMode z p = realEnvelopeMode f p + realEnvelopeMode w p := by
    unfold realEnvelopeMode
    rw [evalMode_congr_ae 0 p.2 p.1 hZ,evalMode_add 0 p.2 p.1
      (fun l => (hf l).aestronglyMeasurable) (fun l => (hw l).aestronglyMeasurable) hF hW,Complex.add_re]
  have hLiftAdd (q : ℝ) (i : Axis) : ∀ l, phaseModeDerivative q i z l =ᵐ[volume]
      (phaseModeDerivative q i f + phaseModeDerivative q i w) l := by
    intro l
    filter_upwards [hsum l] with ξ hξ
    simp only [phaseModeDerivative,Pi.add_apply] at hξ ⊢
    rw [hξ,mul_add]
  have hDsum (q : ℝ) (i : Axis) : realEnvelopeMode (phaseModeDerivative q i z) p =
      realEnvelopeMode (phaseModeDerivative q i f) p + realEnvelopeMode (phaseModeDerivative q i w) p :=
    hAdd (phaseModeDerivative_measurable q i hf) (phaseModeDerivative_measurable q i hw)
      (modeSourceNorm_phaseModeDerivative_lt_top _ _ _ hf (hf₁.trans_lt ENNReal.ofReal_lt_top))
      (modeSourceNorm_phaseModeDerivative_lt_top _ _ _ hw hw₁) (hLiftAdd q i)
  have hCost (F G : ℝ) (hFK : F ≤ K) (hGK : G ≤ K) :
      F*B + G*(ε^10)⁻¹*H ≤ C := by
    dsimp only [C]
    rw [mul_assoc G,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hFK hB) (mul_le_mul_of_nonneg_right hGK (by positivity))
  have hW := hOrd hε hε₁ hw hH hHw p
  refine ⟨?_,?_,?_,?_⟩
  · rw [hAdd hf hw (hf₀.trans_lt ENNReal.ofReal_lt_top) hw₀ hsum]
    exact ((abs_add_le _ _).trans (add_le_add (hRead hB hf hf₀) hW.1)).trans (hCost N J hNK hJK)
  · intro i
    rw [hDsum 0 i]
    have hF : modeSourceNorm 0 1 (phaseModeDerivative 0 i f) ≤ ENNReal.ofReal B :=
      (by simpa using modeSourceNorm_phaseModeDerivative_le 0 i 0 hf :
        modeSourceNorm 0 1 (phaseModeDerivative 0 i f) ≤ modeSourceNorm 1 1 f).trans hf₁
    exact ((abs_add_le _ _).trans (add_le_add (hRead hB (phaseModeDerivative_measurable 0 i hf) hF)
      (hW.2.1 i))).trans (hCost N J hNK hJK)
  · have hQpos : 0 < Q := zero_lt_one.trans_le hQ
    have hF : modeSourceNorm 0 1 (phaseModeDerivative Q 2 f) ≤ ENNReal.ofReal ((1+Q)*B) := by
      have hh := (modeSourceNorm_phaseModeDerivative_le Q 2 0 hf).trans (mul_le_mul_right hf₁ _)
      simpa only [Nat.zero_add,abs_of_nonneg hQpos.le,← ENNReal.ofReal_mul (by positivity : 0 ≤ 1+Q),
        ← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ 1+Q)] using hh
    have hF' : |Q⁻¹ * realEnvelopeMode (phaseModeDerivative Q 2 f) p| ≤ (2*N)*B := by
      rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hQpos.le),← div_eq_inv_mul]
      apply (div_le_iff₀ hQpos).mpr
      have hh := hRead (show 0 ≤ (1+Q)*B by positivity) (phaseModeDerivative_measurable Q 2 hf) hF
      refine hh.trans ?_
      have hPrice : 1+Q ≤ 2*Q := by linarith only [hQ]
      calc
        N*((1+Q)*B) ≤ N*((2*Q)*B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPrice hB) hN
        _ = 2*N*B*Q := by ring
    have hZero : cylinderEnvelopeDifferentiated 1 (![] : Fin 0 → Option Index) w = w := by
      funext l ξ
      simp [cylinderEnvelopeDifferentiated]
    have hWlift : modeSourceNorm 1 1 (cylinderEnvelopeDifferentiated 1 (![] : Fin 0 → Option Index) w) < ∞ := by
      rwa [hZero]
    have hTmp := hLift hε hε₁ Q hQ hw hH hHw (![] : Fin 0 → Option Index) (by decide) hWlift p
    rw [hZero] at hTmp
    have hW' : |Q⁻¹ * realEnvelopeMode (phaseModeDerivative Q 2 w) p| ≤ A*(ε^10)⁻¹*H := by
      rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hQpos.le),← div_eq_inv_mul]
      exact (div_le_iff₀ hQpos).mpr (hTmp.2.trans_eq (by ring))
    rw [hDsum Q 2,mul_add]
    exact ((abs_add_le _ _).trans (add_le_add hF' hW')).trans (hCost (2*N) A (le_max_left _ _) hAK)
  · intro i b
    exact (hSecond hε hε₁ s n a u j hB hH hBf hHw p i b).trans (hCost N D hNK hDK)

end QG.Scalar.Geometry.AuxiliaryPrice
