import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierStationarySelection

noncomputable section
open Filter MeasureTheory
open scoped ENNReal
namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

open private modeSourceNorm_phaseModeDerivative_two_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialCarrierExtension

set_option maxHeartbeats 2000000

theorem exists_initialCarrierLocalizedCauchy_of_stationaryWindow (c : Constants) {B : ℝ} (hB : 0 ≤ B)
    (W : CarrierStationaryWindow c B)
    {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ L > 0, ∃ C₀ C₁ C₂ : ℝ≥0∞, C₀ < ∞ ∧ C₁ < ∞ ∧ C₂ < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity 45 (z j))
        auxPrice Q 45 a (7 * (L * weakScale S ^ 2)) ∧
        (∀ (j : AuxiliarySlot) (n : ℕ), auxModeCost 45 Q
          (fun l k => (‖shiftedFrequency Q l k‖ : ℂ)^n * graphDensity 45 (z j) l k) < ∞) ∧
        ∃ E : CarrierEntranceSlice c Q u a,
        selectedCarrierEntrance (S := S) (Q := Q) W u = some (a,E.development) ∧
        ∀ (p : Space3) (β : ContDiffBump p), β.rIn = rIn → β.rOut = rOut →
        ∃ V : ReducedComponent → ModeDensity, ∃ G : ReducedRate → ModeDensity,
          (∀ j l, Measurable (V j l)) ∧ (∀ k l, Measurable (G k l)) ∧
          (∀ j, ModeConjugateSymmetric (V j)) ∧ (∀ k, ModeConjugateSymmetric (G k)) ∧
          (∀ j q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (V j) ≤ C₀ * ENNReal.ofReal (weakScale S ^ 2)) ∧
          (∀ k q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (G k) ≤ C₁ * ENNReal.ofReal (weakScale S)) ∧
          (∀ j q, q = 1 ∨ q = 2 → CarrierSlowBound Q q (G (0,j)) (C₂ * ENNReal.ofReal (weakScale S ^ 2))) ∧
          (∀ i j, G (i.succ,j) = phaseModeDerivative Q i (V j)) ∧
          (∀ j m, MemLp (cylinderWeightedMode m (V j)) 2 phaseFrequencyMeasure) ∧
          (∀ k m, MemLp (cylinderWeightedMode m (G k)) 2 phaseFrequencyMeasure) ∧
          E.AgreesOn V G (Metric.ball p β.rIn) := by
  let L := W.radius
  let K := W.valueBudget
  let C := W.rateBudget
  let M := W.slowBudget
  have hL : 0 < L := W.radius_pos
  have hK : K < ⊤ := W.value_finite
  have hC : C < ⊤ := W.rate_finite
  have hM : M < ⊤ := W.slow_finite
  have hInit := W.eventual
  obtain ⟨N, hN, hLocal⟩ := localize_cylinderCauchy_uniform_with_profiles hIn hOut
  obtain ⟨F, hF, hSlow⟩ := initialCarrierSlowPrice_quadratic c hB hL.le
  let A := K * ((freeCarrierConstant c + 1) * ENNReal.ofReal B + affineValueConstant * ENNReal.ofReal L)
  let D := C * (freeCarrierConstant c * ENNReal.ofReal B + affineRateConstant * ENNReal.ofReal L)
  have hA : A < ∞ := ENNReal.mul_lt_top hK (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨freeCarrierConstant_lt_top c, ENNReal.one_lt_top⟩)
      ENNReal.ofReal_lt_top, ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩)
  have hD : D < ∞ := ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top⟩)
  refine ⟨L, hL, N * A, N * (A + D), N * (M * F), ENNReal.mul_lt_top hN hA,
    ENNReal.mul_lt_top hN (ENNReal.add_lt_top.mpr ⟨hA, hD⟩),
    ENNReal.mul_lt_top hN (ENNReal.mul_lt_top hM hF), ?_⟩
  filter_upwards [hInit, hSlow, eventually_ge_atTop (1 : ℝ),
    weakScale_tendsto_zero.eventually_lt_const zero_lt_one] with S hInitS hSlowS hS hμ
  intro Q u hInput
  let entry := W.chooseInput (hInitS Q u hInput)
  let z := entry.graph
  let V := entry.values
  let G := entry.rates
  have hV := entry.value_measurable
  have hG := entry.rate_measurable
  have hVn (j : ReducedComponent) : modeSourceNorm 45 1 (V j) ≤ K *
      ((freeCarrierConstant c + 1) * ENNReal.ofReal (B * weakScale S ^ 2) +
        affineValueConstant * ENNReal.ofReal (L * weakScale S ^ 2)) := entry.value_price j
  have hGn (k : ReducedRate) (q : ℝ≥0∞) (hq : q = 1 ∨ q = 2) :
      modeSourceNorm 45 q (G k) ≤ C *
        (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
          affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2)) := entry.rate_price k q hq
  have hVG := entry.rate_slow
  have hOrbit := entry.envelope
  let q := ENNReal.ofReal (weakScale S ^ 2)
  let r := ENNReal.ofReal (weakScale S)
  have hqr : q ≤ r := ENNReal.ofReal_le_ofReal
    ((pow_two _).le.trans (mul_le_of_le_one_right (weakScale_nonneg hS) hμ.le))
  have hVb (j : ReducedComponent) : modeSourceNorm 45 1 (V j) ≤ A * q := by
    refine (hVn j).trans_eq ?_
    simp only [A, q, ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hL.le, add_mul, mul_assoc]
  have hGb (k : ReducedRate) (s : ℝ≥0∞) (hs : s = 1 ∨ s = 2) :
      modeSourceNorm 45 s (G k) ≤ D * r := by
    refine (hGn k s hs).trans ?_
    simp only [D, ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hL.le]
    rw [mul_assoc C, add_mul]
    simp only [mul_assoc]
    exact mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hqr)))
  have hSlowV (j : ReducedComponent) (s : ℝ≥0∞) (hs : s = 1 ∨ s = 2) :
      CarrierSlowBound Q s (G (0,j)) ((M * F) * q) := by
    obtain ⟨h₁, h₂⟩ := carrierSlowBound_iff.mp (hVG j s hs)
    have he : M * initialCarrierSlowPrice c B L S ≤ (M * F) * q := by
      rw [mul_assoc]
      exact mul_le_mul' le_rfl hSlowS
    exact carrierSlowBound_iff.mpr ⟨h₁.trans he, h₂.trans he⟩
  let E := entry.slice
  have hRead := entry.jet
  have hMoments (j : AuxiliarySlot) (n : ℕ) : auxModeCost 45 Q
      (fun l k => (‖shiftedFrequency Q l k‖ : ℂ)^n * graphDensity 45 (z j) l k) < ∞ :=
    auxModeCost_shiftedNormMoment_of_axisMoments (z j) fun i =>
      auxModeCost_shiftedAxisMoment_of_translationOrbit (z j)
        ((contDiff_apply ℝ (ModeGraph Q) j).comp (contDiff_physicalOrbit_of_envelopeOrbit hOrbit)) i n
  refine ⟨z,entry.real,entry.norm,entry.price,hMoments,E,W.selected_eq (hInitS Q u hInput),?_⟩
  intro p β hβIn hβOut
  obtain ⟨V', G', hV', hG', hVreal, hGreal, hVn', hGn', hSlow', hComp', hSame, hVeq, hGeq⟩ :=
    hLocal p β hβIn hβOut Q V G (A * q) (D * r) ((M * F) * q)
      (ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top) (ENNReal.mul_lt_top hD ENNReal.ofReal_lt_top)
      hV hG entry.value_real entry.rate_real hVb hGb hSlowV entry.spatial
  have hχ := (carrierBumpFourier β).continuous.measurable
  have hCut (s : ℕ) (p : ℝ≥0∞) :
      modeSourceNorm s p (spatialCutMode (carrierBumpFourier β)) < ⊤ := by
    rw [spatialCutMode_norm]
    exact (carrierBumpFourier_weighted_memLp β s p).eLpNorm_lt_top
  have hK (s : ℕ) : normalizedProductConstant s < ⊤ :=
    ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top
  have hLocalizedValue (j : ReducedComponent) (s : ℕ) : modeSourceNorm s 2 (V' j) < ⊤ := by
    rw [hVeq]
    exact (localCarrierMode_L1_left (Or.inr rfl) hχ (hV j)).trans_lt
      (ENNReal.mul_lt_top (hK s) (ENNReal.mul_lt_top (entry.value_high j s) (hCut s 2)))
  refine ⟨V', G', hV', hG', hVreal, hGreal, ?_, ?_, ?_, hComp',
    fun j m => cylinderL2_of_modeSourceNorm_two m (hV' j) (hLocalizedValue j _), ?_, ?_⟩
  · intro j s hs
    exact (hVn' j s hs).trans_eq (mul_assoc N A q).symm
  · intro k s hs
    refine (hGn' k s hs).trans ?_
    change N * (A * q + D * r) ≤ (N * (A + D)) * r
    calc
      _ ≤ N * (A * r + D * r) :=
        mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hqr) le_rfl)
      _ = _ := by rw [mul_assoc N (A + D), add_mul]
  · intro j s hs
    rw [mul_assoc N (M * F) q]
    exact hSlow' j s hs
  · intro k m
    apply cylinderL2_of_modeSourceNorm_two m (hG' k)
    obtain ⟨i,j⟩ := k
    induction i using Fin.cases with
    | zero =>
      rw [hGeq]
      exact (localCarrierMode_L1_right (Or.inr rfl) hχ (hG (0,j))).trans_lt
        (ENNReal.mul_lt_top (hK _) (ENNReal.mul_lt_top (hCut _ 1) (entry.rate_high j _)))
    | succ i =>
      rw [hComp']
      exact (modeSourceNorm_phaseModeDerivative_two_le Q i _ (hV' j)).trans_lt
        (ENNReal.mul_lt_top enorm_lt_top (hLocalizedValue j _))
  · intro t
    exact ⟨fun j x hx => ((hSame t x hx).1 j).trans ((hRead t).1 j x (Set.mem_univ _)),
      fun k x hx => ((hSame t x hx).2 k).trans ((hRead t).2 k x (Set.mem_univ _))⟩


end QG.Scalar.Geometry.AuxiliaryPrice
