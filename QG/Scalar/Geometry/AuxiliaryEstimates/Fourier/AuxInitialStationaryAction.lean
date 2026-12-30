import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialStationarySeed
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialFinite

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet

open private aux_graph_regular baseDensityValues_add_aux carrierTT_rates flatRate_test_integrable
  eventually_valueBall_lt from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialADM

open private densityValueOffset_coords_lt baseDensityValues_coords_continuous carrier_margins from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialFinite

set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

/-- The physical weak identity is assembled using the original ADM trace
argument on the smooth witness of the same modal solve. -/
theorem exists_initialCarrierSmoothADM_of_valueBall_with_envelopeOrbit {s : ℕ} (hs₁ : 1 ≤ s) (hs : s ≤ 45)
    (c : Constants) (B : ℝ) (hB : 0 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ L > 0, ∀ᶠ S in atTop, ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph s Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity s (z j))
        auxPrice Q s a (7 * (L * weakScale S ^ 2)) ∧
        ContDiff ℝ ∞ (fun x j => envelopeTranslateModeGraph s x (z j)) ∧
        ∀ t, ∃ y : Amp, SmoothEnergy y ∧
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
          (∀ f ∈ auxFields (a t), ContDiff ℝ ∞ f) ∧
          (∀ x, 1 / 2 < (baseDensityValues c y (a t) x).metric.det) ∧
          (∀ x, ‖densityValueOffset (baseDensityValues c y (a t) x)‖ < ε) ∧
          (∀ i, MemLp (fun x => (baseDensityRates c y (a t) x).entry i) 2 volume) ∧
          ∀ v : Aux, QG.ScalarModel.variation v → weakVariation c y (a t) v = 0 := by
  obtain ⟨P, r, K, hK, hcoeff, L, hL, hSolve⟩ := exists_initialCarrierFourierGraph_envelopeOrbit hs c B hB
  obtain ⟨δ, hδ, hmargin⟩ := affineCarrier_metric_det_margin
  refine ⟨L, hL, ?_⟩
  filter_upwards [hSolve, eventually_valueBall_lt c B L (min δ ε) hB hL.le (lt_min hδ hε),
    eventually_ge_atTop (1 : ℝ), weakScale_tendsto_zero.eventually_lt_const zero_lt_one]
    with S hSolve hsmall hS hμ₁
  intro Q u hu
  let b := ENNReal.ofReal ((freeCarrierConstant c).toReal * B * weakScale S)
  let ρ := L * weakScale S ^ 2
  obtain ⟨hEval, hTaylor, hSolve⟩ := hSolve
  obtain ⟨z, hzR, hz, hprice, hEq, hOrbit⟩ := hSolve Q u hu
  have hSmooth := reconstructedAux_smooth_of_translationOrbit z (contDiff_physicalOrbit_of_envelopeOrbit hOrbit)
  refine ⟨z, hzR, hz, hprice, hOrbit, fun t => ?_⟩
  obtain ⟨label, hy, hread⟩ := CarrierLabels.carrierEnergy c hu t
  let y := energyData c label
  let a := reconstructedAux Q (fun j => graphDensity s (z j)) t
  have ha : ∀ f ∈ auxFields a, ContDiff ℝ s f := aux_graph_regular z
  let H := carrierFreeValues c u
  let W := carrierFreeRates c Q u
  have hH := carrierFreeValues_measurable c u
  have hW := carrierFreeRates_measurable c Q u
  obtain ⟨hFree, wFree, wFree₂⟩ := CarrierInput_freeBudgets hs c hu
  have hb : freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) = b := by
    rw [← ENNReal.ofReal_toReal (freeCarrierConstant_lt_top c).ne,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← mul_assoc]
  have hFree' (i : ValueIndex) : modeSourceNorm s 1 (H i) ≤ b := by
    rw [← hb]
    refine (hFree i).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    exact mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (weakScale_nonneg hS) hμ₁.le (by decide : (2 : ℕ) ≠ 0)) hB
  have wFree' (i : RateIndex) : modeSourceNorm s 1 (W i) ≤ b := (wFree i).trans hb.le
  have hValue (x : Space3) (i : ValueIndex) :
      evalMode Q (affineCarrierValues s H z i) t x =
        (densityValueOffset (baseDensityValues c y a x) i : ℂ) := by
    rw [baseDensityValues_add_aux]
    exact evalMode_affineCarrierValues_physical hs₁ hzR t x i (hH i)
      ((hFree' i).trans_lt ENNReal.ofReal_lt_top) ((evalMode_carrierFree_physical hs c hu t x hread).1 i)
  have hRate (x : Space3) (i : RateIndex) :
      evalMode Q (affineCarrierRates s W z i) t x = ((baseDensityRates c y a x).entry i : ℂ) := by
    rw [baseDensityRates_add_aux hy (fun f hf => (ha f hf).of_le (by exact_mod_cast hs₁))]
    exact evalMode_affineCarrierRates_physical hs₁ hzR t x i (hW i)
      ((wFree' i).trans_lt ENNReal.ofReal_lt_top) ((evalMode_carrierFree_physical hs c hu t x hread).2 i)
  have hdet (x : Space3) : 1 / 2 < (baseDensityValues c y a x).metric.det := by
    have hδ' := hsmall.trans_le (ENNReal.ofReal_le_ofReal (min_le_left δ ε))
    simpa only [perturbValues_densityValueOffset] using hmargin hH hFree' hz hδ' (hValue x)
  have hvalueBound (x : Space3) : ‖densityValueOffset (baseDensityValues c y a x)‖ < ε := by
    have hε' := hsmall.trans_le (ENNReal.ofReal_le_ofReal (min_le_right δ ε))
    exact affineCarrier_valueOffset_lt hε hH hFree' hz hε' (hValue x)
  have hD (i : RateIndex) : MemLp (fun x => (baseDensityRates c y a x).entry i) 2 volume := by
    have he : Complex.re ∘ evalMode Q (affineCarrierRates s W z i) t =
        fun x => (baseDensityRates c y a x).entry i := by
      funext x
      exact congrArg Complex.re (hRate x i)
    rw [← he]
    apply evalMode_re_memLp_two
    refine evalMode_memLp_two (s := s) Q t (affineCarrierRates_measurable hW z i) ?_ ?_
    · refine (affineCarrierRates_bound z i (Or.inl rfl)).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
      · exact (wFree' i).trans_lt ENNReal.ofReal_lt_top
      · exact ENNReal.mul_lt_top affineRateConstant_lt_top enorm_lt_top
    · refine (affineCarrierRates_bound z i (Or.inr rfl)).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
      · exact (wFree₂ i).trans_lt (hb.le.trans_lt ENNReal.ofReal_lt_top)
      · exact ENNReal.mul_lt_top affineRateConstant_lt_top enorm_lt_top
  refine ⟨y, hy, hread, hSmooth t, hdet, hvalueBound, hD, ?_⟩
  have hTaylor' : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) *
      periodicValueBall b ρ) ≤ (r : ℝ≥0∞) := by
    refine (le_mul_of_one_le_left bot_le (show (1 : ℝ≥0∞) ≤ 2 by norm_num)).trans ?_
    rwa [← mul_assoc]
  obtain ⟨hF, hFM⟩ := periodicResidualFlux_ball_mass c hK hcoeff hH hW ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top hFree' wFree' (fun i => (wFree₂ i).trans hb.le) hEval hTaylor' hz
  have hLoads (x : Space3) := evalMode_periodicResidual_of_rateTraces c hK hcoeff hH hW
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top hFree' wFree' hEval hTaylor' hz t x (hValue x) (hRate x)
  obtain ⟨hqt, hqd, hpt, hpd⟩ := carrierTT_rates hy hu t hread
  intro v hv
  apply phasewise_graphWeakVariation_of_residualTraces hs₁ t hzR hEq hy hv hqt hqd hpt hpd
    (flatRate_test_integrable c hy hv) hF hFM (fun x => (by norm_num : (0 : ℝ) < 1 / 2).trans (hdet x))
  · intro j x
    have h := congrArg Complex.re ((hLoads x).1 j)
    simpa only [Complex.ofReal_re, perturbValues_densityValueOffset] using h
  · intro i j x
    have h := congrArg Complex.re ((hLoads x).2 i j)
    simpa only [Complex.ofReal_re, perturbValues_densityValueOffset] using h

/-- The physical weak identity is assembled using the original ADM trace
argument on the smooth witness of the same modal solve. -/
theorem exists_initialCarrierSmoothADM_of_valueBall_with_translationOrbit {s : ℕ} (hs₁ : 1 ≤ s) (hs : s ≤ 45)
    (c : Constants) (B : ℝ) (hB : 0 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ L > 0, ∀ᶠ S in atTop, ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph s Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity s (z j))
        auxPrice Q s a (7 * (L * weakScale S ^ 2)) ∧
        ContDiff ℝ ∞ (fun x j => physicalTranslateModeGraph s x (z j)) ∧
        ∀ t, ∃ y : Amp, SmoothEnergy y ∧
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
          (∀ f ∈ auxFields (a t), ContDiff ℝ ∞ f) ∧
          (∀ x, 1 / 2 < (baseDensityValues c y (a t) x).metric.det) ∧
          (∀ x, ‖densityValueOffset (baseDensityValues c y (a t) x)‖ < ε) ∧
          (∀ i, MemLp (fun x => (baseDensityRates c y (a t) x).entry i) 2 volume) ∧
          ∀ v : Aux, QG.ScalarModel.variation v → weakVariation c y (a t) v = 0 := by
  obtain ⟨L,hL,hSolve⟩ := exists_initialCarrierSmoothADM_of_valueBall_with_envelopeOrbit hs₁ hs c B hB ε hε
  refine ⟨L,hL,hSolve.mono ?_⟩
  intro S hS Q u hu
  obtain ⟨z,hReal,hn,hPrice,hOrbit,hRead⟩ := hS Q u hu
  exact ⟨z,hReal,hn,hPrice,contDiff_physicalOrbit_of_envelopeOrbit hOrbit,hRead⟩

theorem exists_initialCarrierSmoothADM_of_valueBall {s : ℕ} (hs₁ : 1 ≤ s) (hs : s ≤ 45)
    (c : Constants) (B : ℝ) (hB : 0 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ L > 0, ∀ᶠ S in atTop, ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph s Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity s (z j))
        auxPrice Q s a (7 * (L * weakScale S ^ 2)) ∧
        ∀ t, ∃ y : Amp, SmoothEnergy y ∧
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
          (∀ f ∈ auxFields (a t), ContDiff ℝ ∞ f) ∧
          (∀ x, 1 / 2 < (baseDensityValues c y (a t) x).metric.det) ∧
          (∀ x, ‖densityValueOffset (baseDensityValues c y (a t) x)‖ < ε) ∧
          (∀ i, MemLp (fun x => (baseDensityRates c y (a t) x).entry i) 2 volume) ∧
          ∀ v : Aux, QG.ScalarModel.variation v → weakVariation c y (a t) v = 0 := by
  obtain ⟨L,hL,hSolve⟩ := exists_initialCarrierSmoothADM_of_valueBall_with_translationOrbit hs₁ hs c B hB ε hε
  refine ⟨L,hL,hSolve.mono ?_⟩
  intro S hS Q u hu
  obtain ⟨z,hReal,hn,hPrice,_,hRead⟩ := hS Q u hu
  exact ⟨z,hReal,hn,hPrice,hRead⟩

/-- The actual zero-source action is stationary at the phasewise
amplitude and auxiliary returned by the priced periodic Newton solve. -/
theorem exists_initialCarrierFourierADM_stationary_with_envelopeOrbit {s : ℕ} (hs₁ : 1 ≤ s) (hs : s ≤ 45)
    (c : Constants) (B : ℝ) (hB : 0 ≤ B) :
    ∃ L > 0, ∀ᶠ S in atTop, ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph s Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity s (z j))
        auxPrice Q s a (7 * (L * weakScale S ^ 2)) ∧
        ContDiff ℝ ∞ (fun x j => envelopeTranslateModeGraph s x (z j)) ∧
        ∀ t, ∃ y : Amp, SmoothEnergy y ∧
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
          (∀ x, 1 / 2 < (baseDensityValues c y (a t) x).metric.det) ∧
          Energy.Stationary c y 0 (a t) := by
  obtain ⟨δ, hδ, hfinite⟩ := zeroSource_finite_of_values_close c
  obtain ⟨r, hr, hmargins⟩ := carrier_margins c
  obtain ⟨L, hL, h⟩ := exists_initialCarrierSmoothADM_of_valueBall_with_envelopeOrbit hs₁ hs c B hB (min δ r) (lt_min hδ hr)
  refine ⟨L, hL, h.mono fun S hS Q u hu => ?_⟩
  obtain ⟨z, hReal, hnorm, hprice, hOrbit, ht⟩ := hS Q u hu
  refine ⟨z, hReal, hnorm, hprice, hOrbit, fun t => ?_⟩
  obtain ⟨y, hy, hread, hreg, hdet, hV, hD, hweak⟩ := ht t
  have hf := hfinite y _ (baseDensityValues_coords_continuous c hy fun f hf => (hreg f hf).continuous)
    (fun x => densityValueOffset_coords_lt hδ ((hV x).trans_le (min_le_left δ r))) hD
  refine ⟨y, hy, hread, hdet, zeroSource_stationary_of_smooth_compactWeak hy hreg ?_
    (hmargins hy (fun p => (hV p).trans_le (min_le_right δ r))) hf hweak⟩
  intro f hf
  obtain ⟨i, rfl⟩ := mem_auxFields_iff.mp hf
  exact ⟨reconstructedAux_graph_slot_end Q t z i,
    fun j => reconstructedAux_graph_slot_partialD_memLp_two hs₁ Q t z i j,
    reconstructedAux_graph_slot_memLp_six hs₁ Q t z i⟩

/-- The actual zero-source action is stationary at the phasewise
amplitude and auxiliary returned by the priced periodic Newton solve. -/
theorem exists_initialCarrierFourierADM_stationary_with_translationOrbit {s : ℕ} (hs₁ : 1 ≤ s) (hs : s ≤ 45)
    (c : Constants) (B : ℝ) (hB : 0 ≤ B) :
    ∃ L > 0, ∀ᶠ S in atTop, ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph s Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity s (z j))
        auxPrice Q s a (7 * (L * weakScale S ^ 2)) ∧
        ContDiff ℝ ∞ (fun x j => physicalTranslateModeGraph s x (z j)) ∧
        ∀ t, ∃ y : Amp, SmoothEnergy y ∧
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
          (∀ x, 1 / 2 < (baseDensityValues c y (a t) x).metric.det) ∧
          Energy.Stationary c y 0 (a t) := by
  obtain ⟨L,hL,hSolve⟩ := exists_initialCarrierFourierADM_stationary_with_envelopeOrbit hs₁ hs c B hB
  refine ⟨L,hL,hSolve.mono ?_⟩
  intro S hS Q u hu
  obtain ⟨z,hReal,hn,hPrice,hOrbit,hRead⟩ := hS Q u hu
  exact ⟨z,hReal,hn,hPrice,contDiff_physicalOrbit_of_envelopeOrbit hOrbit,hRead⟩

theorem exists_initialCarrierFourierADM_stationary {s : ℕ} (hs₁ : 1 ≤ s) (hs : s ≤ 45)
    (c : Constants) (B : ℝ) (hB : 0 ≤ B) :
    ∃ L > 0, ∀ᶠ S in atTop, ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph s Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity s (z j))
        auxPrice Q s a (7 * (L * weakScale S ^ 2)) ∧
        ∀ t, ∃ y : Amp, SmoothEnergy y ∧
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
          (∀ x, 1 / 2 < (baseDensityValues c y (a t) x).metric.det) ∧
          Energy.Stationary c y 0 (a t) := by
  obtain ⟨L,hL,hSolve⟩ := exists_initialCarrierFourierADM_stationary_with_translationOrbit hs₁ hs c B hB
  refine ⟨L,hL,hSolve.mono ?_⟩
  intro S hS Q u hu
  obtain ⟨z,hReal,hn,hPrice,_,hRead⟩ := hS Q u hu
  exact ⟨z,hReal,hn,hPrice,hRead⟩

end QG.Scalar.Geometry.AuxiliaryPrice
