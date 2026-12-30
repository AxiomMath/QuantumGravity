import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeStationaryGraph
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialCarrierMoments
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSmallCarrier
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialWeakFlux

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

open private formalTaylorTail_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientSeries

open private periodicResidualSlope_eventually const_mul_zero_tendsto zero_add_zero_tendsto from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSmallCarrier

set_option maxHeartbeats 3000000

private theorem analyticMode_retains_series {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) {g : (ι → ℝ) → ℝ}
    (hAnalytic : AnalyticAt ℝ g 0) :
    ∃ p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ, ∃ r : ℝ≥0, 0 < r ∧ (r : ℝ≥0∞) < p.radius ∧
      ∃ K : ℝ≥0∞, K < (∞ : ℝ≥0∞) ∧ ModeSubstitutionAt s g r K (coordinateTaylorCoefficient p) := by
  classical
  obtain ⟨p, R, hp⟩ := hAnalytic
  obtain ⟨r, hr₀, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr : 0 < r := by exact_mod_cast hr₀
  let M (n : ℕ) := ‖p (n + 1)‖ₑ
  let C := ∑' n : ℕ, M n * (r : ℝ≥0∞) ^ n
  have hC : C < (∞ : ℝ≥0∞) := formalTaylorTail_lt_top p hr (hrR.trans_le hp.r_le)
  let N := (Fintype.card ι : ℝ≥0∞)
  let a := coordinateTaylorCoefficient p
  refine ⟨p, r, hr, hrR.trans_le hp.r_le, N * C, ENNReal.mul_lt_top (by simp [N]) hC, ?_, ?_⟩
  swap
  · intro f f' h d hf hf' hm hm' hd hh hsmall
    exact (modeTaylorSeries_sub_L1 s a M hf hf' hm hm' hd hh
      (fun n w => coordinateTaylorCoefficient_bound p ⟨n, w⟩) hsmall hC).trans_eq (by
        change N * d * C = N * C * d
        ac_rfl)
  intro f h hf hm hh hsmall hsmall'
  have hB : (∑' w, modeTaylorMajorant s a f w) ≤ N * h * C :=
    modeTaylorMajorant_bound s a M hm (fun n w => coordinateTaylorCoefficient_bound p ⟨n, w⟩) hsmall'
  have hBfinite : (∑' w, modeTaylorMajorant s a f w) < (∞ : ℝ≥0∞) :=
    hB.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp [N]) hh) hC)
  refine ⟨modeTaylorSeries_measurable a hf, (modeTaylorSeries_L1 s a hf).trans (hB.trans_eq ?_), ?_⟩
  · ac_rfl
  · intro Q t x z hz
    have hcomponent (i : ι) : ‖z i‖ ≤ (r : ℝ) := by
      apply ENNReal.ofReal_le_coe.mp
      rw [← Complex.norm_real, ofReal_norm, ← hz i]
      exact (evalMode_enorm_le (s := s) Q t x (fun l => (hf i l).aestronglyMeasurable)).trans
        ((mul_le_mul_right (hm i) _).trans hsmall)
    have hzNorm : ‖z‖ ≤ (r : ℝ) := (pi_norm_le_iff_of_nonneg r.coe_nonneg).mpr hcomponent
    have hzBall : z ∈ Metric.eball (0 : ι → ℝ) R := by
      rw [mem_eball_zero_iff]
      exact (ENNReal.coe_le_coe.mpr hzNorm).trans_lt hrR
    exact evalMode_formalTaylor s hp hzBall Q t x hf (fun i => (hm i).trans_lt hh) hz hBfinite

private theorem rateCoefficient_series_substitutions (s : ℕ) (c : Constants) :
    ∃ P : CoefficientSeries, ∃ r : ℝ≥0, 0 < r ∧ (∀ j, (r : ℝ≥0∞) < (P j).radius) ∧
      ∃ K : ℝ≥0∞, K < (∞ : ℝ≥0∞) ∧
        ∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (coordinateTaylorCoefficient (P j)) := by
  classical
  have h (j : RateCoefficientIndex) : AnalyticAt ℝ (rateCoefficient c j) 0 := by
    rcases j with ⟨i,j⟩ | ⟨j,i,k⟩
    · exact analyticAt_indexedFluxCoefficient c i j
    · exact analyticAt_indexedValueCoefficient c j i k
  choose P r hr hR K hK ha using fun j => analyticMode_retains_series s (h j)
  let u : Finset RateCoefficientIndex := Finset.univ
  have hu : u.Nonempty := Finset.univ_nonempty
  let r' := u.inf' hu r
  let K' := u.sup' hu K
  refine ⟨P, r', (Finset.lt_inf'_iff _).2 (fun j _ => hr j), ?_, K',
    (Finset.sup'_lt_iff _).2 (fun j _ => hK j), ?_⟩
  · intro j
    exact (ENNReal.coe_le_coe.mpr (Finset.inf'_le r (Finset.mem_univ j))).trans_lt (hR j)
  · intro j
    exact modeSubstitution_mono (ha j) (Finset.inf'_le _ (Finset.mem_univ j))
      (Finset.le_sup' _ (Finset.mem_univ j))

private theorem periodicCarrier_largerBall_eventually (c : Constants) (s : ℕ)
    {r : ℝ≥0} (hr : 0 < r) {K : ℝ≥0∞} (hK : K < (∞ : ℝ≥0∞)) (C L : ℝ) :
    ∀ᶠ μ : ℝ in 𝓝 0,
      let b := ENNReal.ofReal (C * μ)
      let ρ := 2 * (L * μ ^ 2)
      (‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall b ρ ≤ (r : ℝ≥0∞)) ∧
      (2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * periodicValueBall b ρ)
        < (r : ℝ≥0∞)) ∧
      periodicResidualSlope c s K (periodicValueBall b ρ) (periodicRateBall b ρ) ≤ (1 / 2 : ℝ≥0∞) := by
  let b (μ : ℝ) := ENNReal.ofReal (C * μ)
  let R (μ : ℝ) := 2 * (L * μ ^ 2)
  let H (μ : ℝ) := periodicValueBall (b μ) (R μ)
  let W (μ : ℝ) := periodicRateBall (b μ) (R μ)
  have hb : Tendsto b (𝓝 0) (𝓝 0) := by
    have h : Continuous b := ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa only [b, mul_zero, ENNReal.ofReal_zero] using h.tendsto 0
  have hR : Tendsto (fun μ => ENNReal.ofReal (R μ)) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun μ => ENNReal.ofReal (R μ)) :=
      ENNReal.continuous_ofReal.comp (by unfold R; fun_prop)
    simpa only [R, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, ENNReal.ofReal_zero] using h.tendsto 0
  have hH : Tendsto H (𝓝 0) (𝓝 0) :=
    zero_add_zero_tendsto hb (const_mul_zero_tendsto hR affineValueConstant_lt_top)
  have hW : Tendsto W (𝓝 0) (𝓝 0) :=
    zero_add_zero_tendsto hb (const_mul_zero_tendsto hR affineRateConstant_lt_top)
  have hE := const_mul_zero_tendsto hH (show ‖(auxFourierNormalization : ℂ)‖ₑ < (∞ : ℝ≥0∞) by simp)
  have hTa := const_mul_zero_tendsto
    (const_mul_zero_tendsto hH (show (Fintype.card ValueIndex : ℝ≥0∞) < (∞ : ℝ≥0∞) by simp))
    (show 2 * normalizedProductConstant s < (∞ : ℝ≥0∞) from
      ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top))
  have hr' : (0 : ℝ≥0∞) < (r : ℝ≥0∞) := by exact_mod_cast hr
  filter_upwards [hE.eventually_lt_const hr', hTa.eventually_lt_const hr',
    periodicResidualSlope_eventually c s hK hH hW] with μ he ht hs
  exact ⟨he.le, ht, hs⟩

/-- Apply the original periodic solve on its priced ball. The larger ball
is used only for differentiating that very fixed point in the same space. -/
theorem exists_initialCarrierFourierGraph_envelopeOrbit {s : ℕ} (hs : s ≤ 45)
    (c : Constants) (B : ℝ) (hB : 0 ≤ B) :
    ∃ P : CoefficientSeries, ∃ r : ℝ≥0, ∃ K : ℝ≥0∞, K < (∞ : ℝ≥0∞) ∧
      (∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (coordinateTaylorCoefficient (P j))) ∧
      ∃ L > 0, ∀ᶠ S in atTop,
        let ρ := L * weakScale S ^ 2
        let b := ENNReal.ofReal ((freeCarrierConstant c).toReal * B * weakScale S)
        (‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall b ρ ≤ (r : ℝ≥0∞)) ∧
        (2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
          periodicValueBall b ρ) ≤ (r : ℝ≥0∞)) ∧
        ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
          ∃ z ∈ RealAuxiliaryModeGraph s Q, ‖z‖ ≤ ρ ∧
            let d := fun j => graphDensity s (z j)
            let a := fun j => coordinateTaylorCoefficient (P j)
            auxPrice Q s (reconstructedAux Q d) (7 * ρ) ∧
            (∀ j l, d j l =ᵐ[volume] residualInverseModes c Q
              (periodicResidualValue c s a (carrierFreeValues c u) (carrierFreeRates c Q u) z)
              (periodicResidualFlux s a (carrierFreeValues c u) (carrierFreeRates c Q u) z) j l) ∧
            ContDiff ℝ ∞ (fun x j => envelopeTranslateModeGraph s x (z j)) := by
  obtain ⟨P, r, hr, hR, K, hK, ha⟩ := rateCoefficient_series_substitutions s c
  let C := (freeCarrierConstant c).toReal * B
  have hC : 0 ≤ C := mul_nonneg ENNReal.toReal_nonneg hB
  obtain ⟨L, hL, δ, hδ, hsmall⟩ := periodicSmallCarrierConditions c s hK hr C hC
  have hwide := weakScale_tendsto_zero.eventually (periodicCarrier_largerBall_eventually c s hr hK C L)
  refine ⟨P, r, K, hK, ha, L, hL, ?_⟩
  filter_upwards [weakScale_tendsto_zero.eventually_lt_const hδ,
    weakScale_tendsto_zero.eventually_lt_const zero_lt_one, eventually_gt_atTop (1 : ℝ), hwide]
    with S hS hS₁ hSpos hwideS
  let μ := weakScale S
  let b := ENNReal.ofReal (C * μ)
  let ρ := L * μ ^ 2
  have hμ : 0 < μ := by
    unfold μ weakScale
    exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hSpos) _)
      (Real.rpow_pos_of_pos (Real.log_pos hSpos) _)
  have hρ : 0 < ρ := mul_pos hL (pow_pos hμ _)
  obtain ⟨hEval, hTaylor, hCenter, hSlope⟩ := hsmall μ hμ.le hS
  obtain ⟨hEvalWide, hTaylorWide, hSlopeWide⟩ := hwideS
  refine ⟨hEval, hTaylor, ?_⟩
  intro Q u hu
  obtain ⟨hFree, wFree₁, wFree₂⟩ := CarrierInput_freeBudgets hs c hu
  have hb : freeCarrierConstant c * ENNReal.ofReal (B * μ) = b := by
    calc
      _ = ENNReal.ofReal ((freeCarrierConstant c).toReal * (B * μ)) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (freeCarrierConstant_lt_top c).ne]
      _ = b := by rw [← mul_assoc]
  have hFree' (i : ValueIndex) : modeSourceNorm s 1 (carrierFreeValues c u i) ≤ b := by
    refine (hFree i).trans (le_trans ?_ hb.le)
    apply mul_le_mul_right
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hB
    exact pow_le_of_le_one hμ.le hS₁.le (by decide : (2 : ℕ) ≠ 0)
  have hWV₁ (i) := (wFree₁ i).trans hb.le
  have hWV₂ (i) := (wFree₂ i).trans hb.le
  have hSlope' : periodicResidualSlope c s K (periodicValueBall b ρ) (periodicRateBall b ρ) ≤
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    norm_num [ENNReal.coe_div] at hSlope ⊢
    exact hSlope
  obtain ⟨z, hReal, hz, hPrice, hEq⟩ := exists_periodicAuxiliarySolve c (q := 1 / 2)
    hρ.le (by norm_num) hK ha (carrierFreeValues_measurable c u) (carrierFreeRates_measurable c Q u)
    (carrierFreeValues_reality c u) (carrierFreeRates_reality c Q u) ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top hFree' hWV₁ hWV₂ hEval hTaylor hCenter hSlope'
  obtain ⟨hmV, hmW₁, hmW₂⟩ := carrierFree_sourceMoments c hu.2 Q s
  refine ⟨z, hReal, hz, hPrice, hEq, ?_⟩
  refine initialAux_envelopeOrbit_smooth_of_sourceMoments c P hr hR hK (q := 1 / 2) (by norm_num) ha
    (carrierFreeValues_measurable c u) (carrierFreeRates_measurable c Q u) ENNReal.ofReal_lt_top
    hFree' hWV₁ hWV₂ hmV hmW₁ hmW₂ hEvalWide hTaylorWide ?_ z
    (hz.trans_lt (by linarith : ρ < 2 * ρ)) hEq
  norm_num [ENNReal.coe_div] at hSlopeWide ⊢
  exact hSlopeWide

/-- Apply the original periodic solve on its priced ball. The larger ball
is used only for differentiating that very fixed point in the same space. -/
theorem exists_initialCarrierFourierGraph_translationOrbit {s : ℕ} (hs : s ≤ 45)
    (c : Constants) (B : ℝ) (hB : 0 ≤ B) :
    ∃ P : CoefficientSeries, ∃ r : ℝ≥0, ∃ K : ℝ≥0∞, K < (∞ : ℝ≥0∞) ∧
      (∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (coordinateTaylorCoefficient (P j))) ∧
      ∃ L > 0, ∀ᶠ S in atTop,
        let ρ := L * weakScale S ^ 2
        let b := ENNReal.ofReal ((freeCarrierConstant c).toReal * B * weakScale S)
        (‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall b ρ ≤ (r : ℝ≥0∞)) ∧
        (2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
          periodicValueBall b ρ) ≤ (r : ℝ≥0∞)) ∧
        ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
          ∃ z ∈ RealAuxiliaryModeGraph s Q, ‖z‖ ≤ ρ ∧
            let d := fun j => graphDensity s (z j)
            let a := fun j => coordinateTaylorCoefficient (P j)
            auxPrice Q s (reconstructedAux Q d) (7 * ρ) ∧
            (∀ j l, d j l =ᵐ[volume] residualInverseModes c Q
              (periodicResidualValue c s a (carrierFreeValues c u) (carrierFreeRates c Q u) z)
              (periodicResidualFlux s a (carrierFreeValues c u) (carrierFreeRates c Q u) z) j l) ∧
            ContDiff ℝ ∞ (fun x j => physicalTranslateModeGraph s x (z j)) := by
  obtain ⟨P,r,K,hK,ha,L,hL,hSolve⟩ := exists_initialCarrierFourierGraph_envelopeOrbit hs c B hB
  refine ⟨P,r,K,hK,ha,L,hL,hSolve.mono ?_⟩
  intro S hS
  obtain ⟨hEval,hTaylor,hGraph⟩ := hS
  refine ⟨hEval,hTaylor,?_⟩
  intro Q u hu
  obtain ⟨z,hReal,hz,hPrice,hEq,hOrbit⟩ := hGraph Q u hu
  exact ⟨z,hReal,hz,hPrice,hEq,contDiff_physicalOrbit_of_envelopeOrbit hOrbit⟩

theorem exists_initialCarrierFourierGraph_smooth {s : ℕ} (hs : s ≤ 45)
    (c : Constants) (B : ℝ) (hB : 0 ≤ B) :
    ∃ P : CoefficientSeries, ∃ r : ℝ≥0, ∃ K : ℝ≥0∞, K < (∞ : ℝ≥0∞) ∧
      (∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (coordinateTaylorCoefficient (P j))) ∧
      ∃ L > 0, ∀ᶠ S in atTop,
        let ρ := L * weakScale S ^ 2
        let b := ENNReal.ofReal ((freeCarrierConstant c).toReal * B * weakScale S)
        (‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall b ρ ≤ (r : ℝ≥0∞)) ∧
        (2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
          periodicValueBall b ρ) ≤ (r : ℝ≥0∞)) ∧
        ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
          ∃ z ∈ RealAuxiliaryModeGraph s Q, ‖z‖ ≤ ρ ∧
            let d := fun j => graphDensity s (z j)
            let a := fun j => coordinateTaylorCoefficient (P j)
            auxPrice Q s (reconstructedAux Q d) (7 * ρ) ∧
            (∀ j l, d j l =ᵐ[volume] residualInverseModes c Q
              (periodicResidualValue c s a (carrierFreeValues c u) (carrierFreeRates c Q u) z)
              (periodicResidualFlux s a (carrierFreeValues c u) (carrierFreeRates c Q u) z) j l) ∧
            ∀ t (f : Function3), f ∈ auxFields (reconstructedAux Q d t) → ContDiff ℝ ∞ f := by
  obtain ⟨P,r,K,hK,ha,L,hL,hSolve⟩ := exists_initialCarrierFourierGraph_translationOrbit hs c B hB
  refine ⟨P,r,K,hK,ha,L,hL,hSolve.mono ?_⟩
  intro S hS
  obtain ⟨hEval,hTaylor,hGraph⟩ := hS
  refine ⟨hEval,hTaylor,?_⟩
  intro Q u hu
  obtain ⟨z,hReal,hz,hPrice,hEq,hOrbit⟩ := hGraph Q u hu
  exact ⟨z,hReal,hz,hPrice,hEq,reconstructedAux_smooth_of_translationOrbit z hOrbit⟩

end QG.Scalar.Geometry.AuxiliaryPrice
