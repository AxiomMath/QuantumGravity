import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxADMWeak
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFreeTraces
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialWeakFlux
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxMetricDeterminant
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxPhysicalLp
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseRegularity
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualTrace
import QG.Scalar.Geometry.Dirichlet.RateContraction

/-! The priced canonical carrier fixed point satisfies the ADM first
variation on each physical slice. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet

private theorem baseDensityValues_add_aux (c : Constants) (y : Amp) (a : Aux) (x : Space3) :
    baseDensityValues c y a x =
      (baseDensityValues c y 0 x).shiftBy (valuesOfJet (auxiliaryJetAt a x)) 1 := by
  have h := densityValues_affine c (Energy.data y) 0 a 1 x
  simpa only [baseDensityValues, valuesOfJet_at, one_smul, zero_add] using h

private theorem aux_graph_regular {s : ℕ} {Q t : ℝ} (z : AuxiliaryModeGraph Q) :
    ∀ f ∈ auxFields (reconstructedAux Q (fun j => graphDensity s (z j)) t), ContDiff ℝ s f := by
  intro f hf
  simp only [auxFields, List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_ofFn',
    Set.mem_range, or_false] at hf
  rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact reconstructedAux_graph_slot_contDiff_order Q t z (false,none)
  · exact reconstructedAux_graph_slot_contDiff_order Q t z (true,none)
  · exact reconstructedAux_graph_slot_contDiff_order Q t z (false,some i)
  · exact reconstructedAux_graph_slot_contDiff_order Q t z (true,some i)

private theorem freeRate_continuous (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (i : RateIndex) : Continuous (fun x => (baseDensityRates c y 0 x).entry i) := by
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · simp only [DensityRates.entry, metricGrad_free]
    exact (partialD_smooth (m := 1) (Energy.position_smooth hy (tt i j)) k).continuous.const_mul _
  · simp only [DensityRates.entry, momentum_free]
    exact (Energy.velocity_smooth hy (tt i j)).continuous.const_mul _
  · exact (Energy.velocity_smooth hy sc).continuous
  · exact (partialD_smooth (m := 1) (Energy.position_smooth hy sc) i).continuous
  · simpa only [DensityRates.entry, baseDensityRates, densityRates, Energy.multipliers,
      Prod.fst_zero, Prod.snd_zero, partialD_zero, Pi.zero_apply] using
      (continuous_const : Continuous (fun _ : Space3 => (0 : ℝ)))
  · simpa only [DensityRates.entry, baseDensityRates, densityRates, Energy.multipliers,
      Prod.snd_zero, Pi.zero_apply, partialD_zero] using
      (continuous_const : Continuous (fun _ : Space3 => (0 : ℝ)))

private theorem flatRate_test_integrable (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    {v : Aux} (hv : QG.ScalarModel.variation v) :
    Integrable (fun x => flatRateForm c (baseDensityRates c y 0 x)
      (ratesOfJet (auxiliaryJetAt v x))) := by
  simp_rw [flatRateForm_expand]
  refine integrable_finsetSum _ fun l _ =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have h := hv _ (auxiliarySlot_mem v l.1)
  have hcont := (partialD_smooth (m := 1) (h.2 2) l.2).continuous
  have hc := h.1.fderiv_apply ℝ (axis l.2)
  have hcoeff := (((freeRate_continuous c hy j).const_mul (rateGradientEntry l i)).add
    ((freeRate_continuous c hy i).mul_const (rateGradientEntry l j))).const_mul (rateEntry c flatValues i j)
  exact (hcoeff.mul hcont).integrable_of_hasCompactSupport hc.mul_left

private theorem carrierTT_rates {y : Amp} (hy : SmoothEnergy y) {S Q B : ℝ}
    {u : CarrierData} (hu : CarrierInput S Q B u) (t : ℝ)
    (hread : ∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) :
    (∀ k x, ∑ i, partialD (position y (tt i i)) k x = 0) ∧
    (∀ j x, ∑ i, partialD (position y (tt i j)) i x = 0) ∧
    (∀ x, ∑ i, velocity y (tt i i) x = 0) ∧
    (∀ j x, ∑ i, partialD (velocity y (tt i j)) i x = 0) := by
  obtain ⟨_, hqt, hqd⟩ := physicalTT (fun i => (u.regular i).1) hu.1.2.2.1 t
  obtain ⟨_, hpt, hpd⟩ := physicalTT (fun i => (u.regular i).2) hu.1.2.2.2.1 t
  have ht : (fun x => ∑ i, position y (tt i i) x) = 0 := by
    funext x
    simpa only [Finset.sum_apply, Pi.zero_apply, ← (hread _).1] using congrFun hqt x
  refine ⟨fun k x => ?_, fun j x => ?_, fun x => ?_, fun j x => ?_⟩
  · rw [← partialD_sum _ (fun i _ => (Energy.position_smooth hy (tt i i)).differentiable
      (by decide) x), ht, partialD_zero]
    rfl
  · simpa only [Finset.sum_apply, Pi.zero_apply, ← (hread _).1] using congrFun (hqd j) x
  · simpa only [Finset.sum_apply, Pi.zero_apply, ← (hread _).2] using congrFun hpt x
  · simpa only [Finset.sum_apply, Pi.zero_apply, ← (hread _).2] using congrFun (hpd j) x

private theorem eventually_valueBall_lt (c : Constants) (B L ε : ℝ)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∀ᶠ S in atTop,
      let b := ENNReal.ofReal ((freeCarrierConstant c).toReal * B * weakScale S)
      let ρ := L * weakScale S ^ 2
      ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall b ρ < ENNReal.ofReal ε := by
  let C := (freeCarrierConstant c).toReal * B
  let d := ‖(auxFourierNormalization : ℂ)‖
  let A := affineValueConstant.toReal
  have hC : 0 ≤ C := mul_nonneg ENNReal.toReal_nonneg hB
  have hA : ENNReal.ofReal A = affineValueConstant :=
    ENNReal.ofReal_toReal affineValueConstant_lt_top.ne
  have hlim : Tendsto (fun S => d * (C * weakScale S + A * (L * weakScale S ^ 2))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
      ((weakScale_tendsto_zero.const_mul C).add
        ((weakScale_tendsto_zero.pow 2).const_mul L |>.const_mul A)).const_mul d
  filter_upwards [hlim.eventually_lt_const hε, eventually_ge_atTop (1 : ℝ)] with S hS hS₁
  have hμ := weakScale_nonneg hS₁
  dsimp only
  change ‖(auxFourierNormalization : ℂ)‖ₑ *
    periodicValueBall (ENNReal.ofReal (C * weakScale S)) (L * weakScale S ^ 2) < _
  rw [periodicValueBall, ← hA, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg hC hμ) (by positivity), ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hS

/-- For every fixed order through 45, the actual carrier fixed point has
the quadratic auxiliary price and satisfies the full compact-test ADM
first variation on each Lebesgue physical slice. The scale cutoff is
uniform in carrier frequency, free profile, phase and spatial position. -/
theorem exists_initialCarrierFourierADM_of_valueBall {s : ℕ} (hs₁ : 1 ≤ s) (hs : s ≤ 45)
    (c : Constants) (B : ℝ) (hB : 0 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ L > 0, ∀ᶠ S in atTop, ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph s Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity s (z j))
        auxPrice Q s a (7 * (L * weakScale S ^ 2)) ∧
        ∀ t, ∃ y : Amp, SmoothEnergy y ∧
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
          (∀ f ∈ auxFields (a t), ContDiff ℝ s f) ∧
          (∀ x, 1 / 2 < (baseDensityValues c y (a t) x).metric.det) ∧
          (∀ x, ‖densityValueOffset (baseDensityValues c y (a t) x)‖ < ε) ∧
          (∀ i, MemLp (fun x => (baseDensityRates c y (a t) x).entry i) 2 volume) ∧
          ∀ v : Aux, QG.ScalarModel.variation v → weakVariation c y (a t) v = 0 := by
  obtain ⟨r, _, K, hK, coeff, hcoeff, L, hL, hSolve⟩ := exists_initialCarrierFourierWeakFlux hs₁ hs c B hB
  obtain ⟨δ, hδ, hmargin⟩ := affineCarrier_metric_det_margin
  refine ⟨L, hL, ?_⟩
  filter_upwards [hSolve, eventually_valueBall_lt c B L (min δ ε) hB hL.le (lt_min hδ hε),
    eventually_ge_atTop (1 : ℝ), weakScale_tendsto_zero.eventually_lt_const zero_lt_one]
    with S hSolve hsmall hS hμ₁
  intro Q u hu
  let b := ENNReal.ofReal ((freeCarrierConstant c).toReal * B * weakScale S)
  let ρ := L * weakScale S ^ 2
  obtain ⟨hEval, hTaylor, hSolve⟩ := hSolve
  obtain ⟨z, hzR, hz, hprice, hEq, _⟩ := hSolve Q u hu
  refine ⟨z, hzR, hz, hprice, fun t => ?_⟩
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
  refine ⟨y, hy, hread, ha, hdet, hvalueBound, hD, ?_⟩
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

/-- The priced carrier fixed point satisfies the compact-test weak ADM identity. -/
theorem exists_initialCarrierFourierADM {s : ℕ} (hs₁ : 1 ≤ s) (hs : s ≤ 45)
    (c : Constants) (B : ℝ) (hB : 0 ≤ B) :
    ∃ L > 0, ∀ᶠ S in atTop, ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph s Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity s (z j))
        auxPrice Q s a (7 * (L * weakScale S ^ 2)) ∧
        ∀ t, ∃ y : Amp, SmoothEnergy y ∧
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
          (∀ f ∈ auxFields (a t), ContDiff ℝ s f) ∧
          (∀ x, 1 / 2 < (baseDensityValues c y (a t) x).metric.det) ∧
          ∀ v : Aux, QG.ScalarModel.variation v → weakVariation c y (a t) v = 0 := by
  obtain ⟨L, hL, h⟩ := exists_initialCarrierFourierADM_of_valueBall hs₁ hs c B hB 1 zero_lt_one
  refine ⟨L, hL, h.mono fun S hS Q u hu => ?_⟩
  obtain ⟨z, hReal, hnorm, hprice, ht⟩ := hS Q u hu
  refine ⟨z, hReal, hnorm, hprice, fun t => ?_⟩
  obtain ⟨y, hy, hread, hregular, hdet, _, _, hweak⟩ := ht t
  exact ⟨y, hy, hread, hregular, hdet, hweak⟩

end QG.Scalar.Geometry.AuxiliaryPrice
