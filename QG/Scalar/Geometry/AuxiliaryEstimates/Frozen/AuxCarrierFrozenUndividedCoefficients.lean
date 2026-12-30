import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenAnalyticReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientReadout

/-! Fixed Fourier L¹ and developed Fourier L² prices for the exact
undivided time, principal and quadratic coefficients. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm carrierRescaledNorm_const_mul from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private cylinderL1_readout_measurable cylinderL1_readout_modeNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderL1Readout
open private analyticAt_reducedUndividedCoefficientTailValue reducedUndividedCoefficientTailValue_zero from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientReadout
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private split_coefficient_reality from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitFlux

set_option maxHeartbeats 2300000 in
theorem exists_carrierUndividedCoefficient_frozen_split {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (q : Option ReducedCoefficient) (m : ℕ) :
    ∃ δ K : ℝ≥0∞, 0 < δ ∧ K < ∞ ∧
    ∀ {ε : ℝ}, |ε| ≤ 1 → ∀ (s n : ℕ) (a : ReducedComponent → HarmonicLp 1)
      (u : CylinderReducedState) {h h₀ : ℝ≥0∞}, h ≤ δ → h₀ ≤ h →
    let Z := configurationSources s n a u
    let C := cylinderUndividedCoefficient P M s Z q
    let C₀ := cylinderUndividedCoefficient P M s a q
    P.Fits s Z → M.Fits s Z → P.Fits s a → M.Fits s a →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (Z j))) →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ t x, let z j := (evalMode 0 (sourceDensity s (Z j)) t x).re
      (∀ k, z ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      z ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ t x, let z j := (evalMode 0 (sourceDensity s (a j)) t x).re
      (∀ k, z ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      z ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ j, modeSourceNorm 0 1 (sourceDensity s (Z j)) ≤ h) →
    (∀ j, modeSourceNorm (2*m) 1 (sourceDensity s (a j)) ≤ h₀) →
    ModeConjugateSymmetric (fun l ξ => (C-C₀) (l,ξ)) ∧
    eLpNorm (cylinderRescaledMode ε m (fun l ξ => C₀ (l,ξ))) 1 phaseFrequencyMeasure ≤ K*h₀ ∧
    carrierRescaledNorm ε m (fun l ξ => (C-C₀) (l,ξ)) ≤
      K*ENNReal.ofReal (carrierReachedConfigurationHigh ε m n u) := by
  obtain ⟨δ,K,hδ,hδfin,hK,hSplit⟩ := exists_analyticMode_frozen_split_readout
    (analyticAt_reducedUndividedCoefficientTailValue c q) (reducedUndividedCoefficientTailValue_zero c q) m
  let N : ℂ := auxFourierNormalization
  refine ⟨δ,‖N‖ₑ*K,hδ,ENNReal.mul_lt_top enorm_lt_top hK,?_⟩
  intro ε hε s n a u h h₀ hδ' hh₀ Z C C₀ hZ hM ha haM hZr har hZball haball hLow hFixed
  obtain ⟨F,A,hFm,hAm,hF₁,hAW,hFD,hFe,hAe⟩ := hSplit hε
    (fun j => sourceDensity s (Z j)) (fun j => sourceDensity s (a j))
    hδ' hh₀ ENNReal.ofReal_lt_top (fun j => sourceDensity_measurable s (Z j))
    (fun j => sourceDensity_measurable s (a j)) hLow hFixed
    (carrierRescaledNorm_reached_source_sub_entrance ε m s n a u)
  have hh₀fin := hh₀.trans_lt (hδ'.trans_lt hδfin)
  have hLink (X : ReducedComponent → HarmonicLp 1) (hX : P.Fits s X) (hXM : M.Fits s X)
      (hXr : ∀ j, ModeConjugateSymmetric (sourceDensity s (X j)))
      (hXball : ∀ t x, let z j := (evalMode 0 (sourceDensity s (X j)) t x).re
        (∀ k, z ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
        z ∈ eball (0 : ReducedComponent → ℝ) M.radius)
      (D : ModeDensity) (hDm : ∀ l, Measurable (D l)) (hD₁ : modeSourceNorm 0 1 D < ∞)
      (hDe : ∀ t x (z : ReducedComponent → ℝ),
        (∀ j, evalMode 0 (sourceDensity s (X j)) t x = (z j : ℂ)) →
        evalMode 0 D t x = (reducedUndividedCoefficientTailValue c q z : ℂ)) :
      let d := cylinderUndividedCoefficient P M s X q
      ModeConjugateSymmetric (fun l ξ => d (l,ξ)) ∧
        ⇑d =ᵐ[phaseFrequencyMeasure] fun p => N * D p.1 p.2 := by
    intro d
    have hd₁ := (cylinderL1_readout_modeNorm d).trans_lt enorm_lt_top
    have hND₁ : modeSourceNorm 0 1 (fun l ξ => N * D l ξ) < ∞ := by
      rw [modeSourceNorm_const_mul]
      exact ENNReal.mul_lt_top enorm_lt_top hD₁
    have hRead (t : ℝ) (x : Space3) :
        evalMode 0 (fun l ξ => d (l,ξ)) t x =
          N * (reducedUndividedCoefficientTailValue c q
            (fun j => (evalMode 0 (sourceDensity s (X j)) t x).re) : ℂ) := by
      rw [← Complex.ofReal_mul]
      exact evalMode_cylinderUndividedCoefficient P M s 0 t x hX hXM _
        (fun j => evalMode_eq_ofReal_re (hXr j) t x) (hXball t x).1 (hXball t x).2 q
    refine ⟨modeConjugateSymmetric_of_real_evalMode 0 (cylinderL1_readout_measurable d) hd₁
      (fun t x => ?_), cylinder_ae_of_mode (cylinderL1_readout_measurable d)
      (fun l => measurable_const.mul (hDm l))
      (evalMode_injective_ae 0 (cylinderL1_readout_measurable d)
        (fun l => measurable_const.mul (hDm l)) hd₁ hND₁ (fun t x => ?_))⟩
    · rw [hRead]
      simp [N, Complex.conj_ofReal]
    · change evalMode 0 (fun l ξ => d (l,ξ)) t x = evalMode 0 (fun l ξ => N * D l ξ) t x
      rw [evalMode_const_mul, hDe t x _ (fun j => evalMode_eq_ofReal_re (hXr j) t x)]
      exact hRead t x
  have hA₁ := (modeSourceNorm_order_mono (Nat.zero_le (2*m)) 1 A).trans_lt
    (hAW.trans_lt (ENNReal.mul_lt_top hK hh₀fin))
  obtain ⟨hCr,hCAe⟩ := hLink Z hZ hM hZr hZball F hFm hF₁ (fun t x => hFe 0 t x)
  obtain ⟨hAr,hAAe⟩ := hLink a ha haM har haball A hAm hA₁ (fun t x => hAe 0 t x)
  refine ⟨split_coefficient_reality hCr hAr,?_,?_⟩
  · have he : cylinderRescaledMode ε m (fun l ξ => C₀ (l,ξ)) =ᵐ[phaseFrequencyMeasure]
        cylinderRescaledMode ε m (fun l ξ => N * A l ξ) := hAAe.mono fun p hp => by
      change C₀ (p.1,p.2) = N * A p.1 p.2 at hp
      simp only [cylinderRescaledMode,hp]
    rw [eLpNorm_congr_ae he]
    refine (eLpNorm_cylinderRescaledMode_one_le_modeSourceNorm hε m
      (fun l => measurable_const.mul (hAm l))).trans ?_
    change modeSourceNorm (2*m) 1 (fun l ξ => N*A l ξ) ≤ _
    rw [modeSourceNorm_const_mul, mul_assoc]
    exact mul_le_mul' le_rfl hAW
  · rw [carrierRescaledNorm_sub_coefficient_eq]
    have he : (fun p : PhaseFrequency => C p - C₀ p) =ᵐ[phaseFrequencyMeasure]
        fun p => N * (F-A) p.1 p.2 := by
      filter_upwards [hCAe,hAAe] with p hcp hap
      change C p = N * F p.1 p.2 at hcp
      change C₀ p = N * A p.1 p.2 at hap
      simp only [hcp,hap,Pi.sub_apply,mul_sub]
    rw [show carrierRescaledNorm ε m (fun l ξ => C (l,ξ) - C₀ (l,ξ)) =
      carrierRescaledNorm ε m (fun l ξ => N * (F-A) l ξ) from
      eLpNorm_congr_ae (he.mono fun p hp => by simp only [cylinderRescaledMode,hp]),
      carrierRescaledNorm_const_mul, mul_assoc]
    exact mul_le_mul' le_rfl hFD

end QG.Scalar.Geometry.AuxiliaryPrice
