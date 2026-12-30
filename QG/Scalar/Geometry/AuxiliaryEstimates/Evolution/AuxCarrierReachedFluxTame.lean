import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConvolutionTame
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedRateProduct
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The principal reached configuration flux uses the physical
coefficient variation and actual projected rate in the tame bound. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal ComplexConjugate

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierCutRescaledNorm_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierProductParseval
open private modeConjugateSymmetric_congr from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality

private theorem exists_reducedCoefficient_variation_le {c : Constants}
    (P : ReducedTaylorData c) (i : ReducedCoefficient) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ z : ReducedComponent → ℝ, ‖z‖ < δ →
      ‖reducedCoefficient c i z - reducedCoefficient c i 0‖ ≤ K * ‖z‖ := by
  have hAnalytic : AnalyticAt ℝ (reducedCoefficient c i) 0 :=
    ⟨P.series i, (P.hasSeries i).hasFPowerSeriesAt⟩
  obtain ⟨K,U,hU,hLip⟩ := (hAnalytic.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨δ,K,hδ,K.coe_nonneg,?_⟩
  intro z hz
  have hz' : z ∈ U := hball (by change dist z 0 < δ; rwa [dist_zero_right])
  have h0 : (0 : ReducedComponent → ℝ) ∈ U := mem_of_mem_nhds hU
  simpa only [dist_eq_norm, sub_zero] using hLip.dist_le_mul z hz' 0 h0

/-- The actual reached principal flux is tame with the pointwise
configuration and rate suprema. Its high coefficient input is the same
normalized analytic Fourier coefficient supplied by the Taylor estimate. -/
theorem exists_eLpNorm_cylinderConfigurationFlux_physical_tame_le {c : Constants}
    (P : ReducedTaylorData c) (i : Axis) (b : Index) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {r : ℕ}, 3 ≤ r →
      ∀ (s n : ℕ) (a : ReducedComponent → HarmonicLp 1)
        (u : CylinderReducedState) (j : ReducedComponent) {U B : ℝ},
      0 ≤ U → 0 ≤ B → U < δ →
      let A := configurationSources s n a u
      let C := normalizedCylinderCoefficient s (coefficientTail P s A (.inl (i,b)))
      let v := u (.inr (b,j))
      let E := (carrierRescaledNorm ε r (fun l k => cylinderCut n v (l,k))).toReal
      let H := (carrierRescaledNorm ε r (fun l k => C (l,k))).toReal
      let L := max 1 (Real.exp (Real.log (2 * ((2*r : ℕ) : ℝ)) * ((2*r : ℕ) : ℝ)^2))
      P.Fits s A →
      (∀ t x, ∃ z : ReducedComponent → ℝ, ‖z‖ ≤ U ∧
        z ∈ eball (0 : ReducedComponent → ℝ) (P.radius (.inl (i,b))) ∧
        ∀ a, evalMode 0 (sourceDensity s (A a)) t x = (z a : ℂ)) →
      (∀ t x, ‖(evalMode 0 (fun l k => cylinderCut n v (l,k)) t x).re‖ ≤ B) →
      ModeConjugateSymmetric (carrierCutJetDensity n v) →
      carrierRescaledNorm ε r (fun l k => C (l,k)) < ∞ →
      carrierRescaledNorm ε r (fun l k => cylinderConfigurationFlux P s n a u j i b (l,k)) ≤
        ‖(auxFourierNormalization : ℂ)‖ₑ⁻¹ *
          ((Fintype.card (Fin (2*r) → Option Index) : ℝ≥0∞) * 2^(2*r) *
            ENNReal.ofReal (L * ((K * U) * E + H * B))) := by
  obtain ⟨δ,K,hδ,hK,hvariation⟩ := exists_reducedCoefficient_variation_le P (.inl (i,b))
  refine ⟨δ, ‖auxFourierNormalization‖ * K, hδ, mul_nonneg (norm_nonneg _) hK, ?_⟩
  intro ε hε hε₁ r hr s n a u j U B hU hB hUδ A C v E H L hfit hread hV hVr hC
  let V := cylinderCut n v
  have hCm (l : ℤ) : Measurable (fun k => C (l,k)) :=
    (Lp.stronglyMeasurable C).measurable.comp (measurable_const.prodMk measurable_id)
  have hC₁ : modeSourceNorm 0 1 (fun l k => C (l,k)) < ∞ :=
    (eLpNorm_cylinderMode_L1_eq _ hCm) ▸ (Lp.memLp C).eLpNorm_lt_top
  have hCsup (t : ℝ) (x : Space3) : ‖(evalMode 0 (fun l k => C (l,k)) t x).re‖ ≤
      (‖auxFourierNormalization‖ * K) * U := by
    obtain ⟨z,hz,hz',h⟩ := hread t x
    rw [evalMode_normalizedCylinderCoefficient_reachedTail P s 0 t x A hfit z h (.inl (i,b)) hz',
      ← Complex.ofReal_mul, Complex.ofReal_re, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((hvariation z (hz.trans_lt hUδ)).trans (mul_le_mul_of_nonneg_left hz hK)) (norm_nonneg _)
  have hCr : ModeConjugateSymmetric (fun l k => C (l,k)) := by
    apply modeConjugateSymmetric_of_real_evalMode 0 hCm hC₁
    intro t x
    obtain ⟨z,_,hz,h⟩ := hread t x
    rw [evalMode_normalizedCylinderCoefficient_reachedTail P s 0 t x A hfit z h (.inl (i,b)) hz,
      ← Complex.ofReal_mul]
    exact Complex.conj_ofReal _
  have hVr' : ModeConjugateSymmetric (fun l k => V (l,k)) :=
    modeConjugateSymmetric_congr (cylinder_ae_section (carrierCutJetDensity_ae n v).symm) hVr
  have hV₁ : MemLp (⇑V) 1 phaseFrequencyMeasure := by
    let I : Fin 0 → Option Index := fun _ => none
    have hV₁ := (carrierCutJet_sourcePrices_finite n v ε 0 I).1
    have hId : cylinderEnvelopeDifferentiated ε I (carrierCutJetDensity n v) = carrierCutJetDensity n v := by
      funext l k
      simp [I, cylinderEnvelopeDifferentiated]
    rw [hId, ← eLpNorm_cylinderMode_L1_eq _ (carrierCutJetDensity_measurable n v)] at hV₁
    exact (show MemLp (fun p => carrierCutJetDensity n v p.1 p.2) 1 phaseFrequencyMeasure from hV₁).ae_eq
      (carrierCutJetDensity_ae n v)
  exact eLpNorm_cylinderRescaledMode_convolution_physical_tame_le C V hε hε₁ hr
    (by positivity) hB hV₁ hCsup hV hCr hVr' hC (carrierCutRescaledNorm_lt_top n v ε r)

end QG.Scalar.Geometry.AuxiliaryPrice
