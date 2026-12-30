import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderLocalizedInitial
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialStationaryCauchy
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxEntranceRadialMoments

/-! The localized extension on the actual initial carrier, with uniform weak-scale prices. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

set_option maxHeartbeats 1500000

/-- The constrained phasewise Cauchy fields chosen before spatial localization. -/
structure CarrierEntranceSlice (c : Constants) (Q : ℝ) (u : CarrierData) (a₀ : ℝ → Aux) where
  amplitude : ℝ → Amp
  development : ℝ → Development
  slice : ∀ t, CylinderInitialSlice c (a₀ t) (amplitude t) (development t)
  stationary : ∀ t, Energy.Stationary c (amplitude t) 0 (a₀ t)
  data : ∀ t i, position (amplitude t) i = alongCarrier Q t (u.q i) ∧
    velocity (amplitude t) i = alongCarrier Q t (u.p i)

/-- Readout of the same unlocalized first jet on a spatial set. -/
def CarrierEntranceSlice.AgreesOn {c : Constants} {Q : ℝ} {u : CarrierData} {a₀ : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a₀) (V : ReducedComponent → ModeDensity)
    (G : ReducedRate → ModeDensity) (D : Set Space3) : Prop :=
  ∀ t, (∀ j x, x ∈ D → evalMode Q (V j) t x = (carrierField (E.development t) j (-1,x) : ℂ)) ∧
    (∀ (k : ReducedRate) x, x ∈ D →
      evalMode Q (G k) t x = (d4 (carrierField (E.development t) k.2) k.1 (-1,x) : ℂ))

theorem CarrierEntranceSlice.localizedTrace {c : Constants} {Q : ℝ} {u : CarrierData} {a₀ : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a₀) {V : ReducedComponent → ModeDensity}
    {G : ReducedRate → ModeDensity} {D : Set Space3} (h : E.AgreesOn V G D) :
    ∀ t, ∃ y : Amp, ∃ Z : Development, CylinderInitialSlice c (a₀ t) y Z ∧
      (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
      (∀ j x, x ∈ D → evalMode Q (V j) t x = (carrierField Z j (-1,x) : ℂ)) ∧
      (∀ (k : ReducedRate) x, x ∈ D → evalMode Q (G k) t x = (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ)) :=
  fun t => ⟨E.amplitude t, E.development t, E.slice t, E.data t, (h t).1, (h t).2⟩

private theorem modeSourceNorm_phaseModeDerivative_two_le {f : ModeDensity} (Q : ℝ) (i : Axis) (n : ℕ)
    (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm n 2 (phaseModeDerivative Q i f) ≤
      ‖((1 + |Q| : ℝ) : ℂ)‖ₑ * modeSourceNorm (n+1) 2 f := by
  rw [← modeSourceNorm_const_mul]
  apply ENNReal.tsum_le_tsum
  intro l
  refine eLpNorm_mono (weightedMode_measurable (phaseModeDerivative_measurable Q i hf l).aestronglyMeasurable) fun k => ?_
  rw [norm_weightedMode, norm_weightedMode, phaseModeDerivative, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h := (norm_auxModeMultiplier_le Q i l k).trans (phaseFrequency_norm_le Q (l,k))
  calc
    auxModeWeight n l k * (‖auxModeMultiplier Q i l k‖ * ‖f l k‖) ≤
        auxModeWeight n l k * (((1 + |Q|) * auxModeWeight 1 l k) * ‖f l k‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _))
        (auxModeWeight_nonneg n l k)
    _ = _ := by simp only [auxModeWeight, pow_succ]; ring

/-- One fixed buffer gives a real extension of the same constrained harmonic
Cauchy data at every phase. Configuration and divided and mean velocity
prices are quadratic, and the full rate price is linear in the weak
scale, independently of the carrier frequency and bump centre at fixed radii. -/
theorem exists_initialCarrierLocalizedCauchy_uniform_with_cylinderMoments (c : Constants) {B : ℝ} (hB : 0 ≤ B)
    {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ L > 0, ∃ C₀ C₁ C₂ : ℝ≥0∞, C₀ < ∞ ∧ C₁ < ∞ ∧ C₂ < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity 45 (z j))
        auxPrice Q 45 a (7 * (L * weakScale S ^ 2)) ∧
        (∀ (j : AuxiliarySlot) (n : ℕ), auxModeCost 45 Q
          (fun l k => (‖shiftedFrequency Q l k‖ : ℂ)^n * graphDensity 45 (z j) l k) < ∞) ∧
        ∃ E : CarrierEntranceSlice c Q u a,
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
  obtain ⟨L, hL, K, C, M, hK, hC, hM, hInit⟩ := exists_initialCarrierReducedCauchy_stationary_with_envelopeOrbit c B hB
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
  obtain ⟨z, hz, hnz, hprice, hOrbit, V, G, hV, hG, hVr, hGr, hVn, hGn, _, hVhigh, hGhigh, hVG, hComp, hFields⟩ := hInitS Q u hInput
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
  choose y Z hZ hStationary hData hVy hGy using hFields
  let E : CarrierEntranceSlice c Q u _ := ⟨y, Z, hZ, hStationary, hData⟩
  have hMoments (j : AuxiliarySlot) (n : ℕ) : auxModeCost 45 Q
      (fun l k => (‖shiftedFrequency Q l k‖ : ℂ)^n * graphDensity 45 (z j) l k) < ∞ :=
    auxModeCost_shiftedNormMoment_of_axisMoments (z j) fun i =>
      auxModeCost_shiftedAxisMoment_of_translationOrbit (z j)
        ((contDiff_apply ℝ (ModeGraph Q) j).comp (contDiff_physicalOrbit_of_envelopeOrbit hOrbit)) i n
  refine ⟨z, hz, hnz, hprice, hMoments, E, ?_⟩
  intro p β hβIn hβOut
  obtain ⟨V', G', hV', hG', hVreal, hGreal, hVn', hGn', hSlow', hComp', hSame, hVeq, hGeq⟩ :=
    hLocal p β hβIn hβOut Q V G (A * q) (D * r) ((M * F) * q)
      (ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top) (ENNReal.mul_lt_top hD ENNReal.ofReal_lt_top)
      hV hG hVr hGr hVb hGb hSlowV hComp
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
      (ENNReal.mul_lt_top (hK s) (ENNReal.mul_lt_top (hVhigh j s) (hCut s 2)))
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
        (ENNReal.mul_lt_top (hK _) (ENNReal.mul_lt_top (hCut _ 1) (hGhigh j _)))
    | succ i =>
      rw [hComp']
      exact (modeSourceNorm_phaseModeDerivative_two_le Q i _ (hV' j)).trans_lt
        (ENNReal.mul_lt_top enorm_lt_top (hLocalizedValue j _))
  · intro t
    exact ⟨fun j x hx => ((hSame t x hx).1 j).trans (hVy t j x),
      fun k x hx => ((hSame t x hx).2 k).trans (hGy t k x)⟩

theorem exists_initialCarrierLocalizedCauchy_uniform_with_shiftedMoments (c : Constants) {B : ℝ} (hB : 0 ≤ B)
    {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ L > 0, ∃ C₀ C₁ C₂ : ℝ≥0∞, C₀ < ∞ ∧ C₁ < ∞ ∧ C₂ < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity 45 (z j))
        auxPrice Q 45 a (7 * (L * weakScale S ^ 2)) ∧
        (∀ (j : AuxiliarySlot) (n : ℕ), auxModeCost 45 Q
          (fun l k => (‖shiftedFrequency Q l k‖ : ℂ)^n * graphDensity 45 (z j) l k) < ∞) ∧
        ∃ E : CarrierEntranceSlice c Q u a,
        ∀ (p : Space3) (β : ContDiffBump p), β.rIn = rIn → β.rOut = rOut →
        ∃ V : ReducedComponent → ModeDensity, ∃ G : ReducedRate → ModeDensity,
          (∀ j l, Measurable (V j l)) ∧ (∀ k l, Measurable (G k l)) ∧
          (∀ j, ModeConjugateSymmetric (V j)) ∧ (∀ k, ModeConjugateSymmetric (G k)) ∧
          (∀ j q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (V j) ≤ C₀ * ENNReal.ofReal (weakScale S ^ 2)) ∧
          (∀ k q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (G k) ≤ C₁ * ENNReal.ofReal (weakScale S)) ∧
          (∀ j q, q = 1 ∨ q = 2 → CarrierSlowBound Q q (G (0,j)) (C₂ * ENNReal.ofReal (weakScale S ^ 2))) ∧
          (∀ i j, G (i.succ,j) = phaseModeDerivative Q i (V j)) ∧
          E.AgreesOn V G (Metric.ball p β.rIn) := by
  obtain ⟨L, hL, C₀, C₁, C₂, hC₀, hC₁, hC₂, hSolve⟩ :=
    exists_initialCarrierLocalizedCauchy_uniform_with_cylinderMoments c hB hIn hOut
  refine ⟨L, hL, C₀, C₁, C₂, hC₀, hC₁, hC₂, hSolve.mono ?_⟩
  intro S hS Q u hu
  obtain ⟨z, hz, hn, hP, hShift, E, hLocal⟩ := hS Q u hu
  refine ⟨z, hz, hn, hP, hShift, E, ?_⟩
  intro p β hb₁ hb₂
  obtain ⟨V, G, hV, hG, hVr, hGr, hVn, hGn, hSlow, hComp, _, _, hRead⟩ := hLocal p β hb₁ hb₂
  exact ⟨V, G, hV, hG, hVr, hGr, hVn, hGn, hSlow, hComp, hRead⟩

/-- One fixed buffer gives a real extension of the same constrained harmonic
Cauchy data at every phase. Configuration and divided and mean velocity
prices are quadratic, and the full rate price is linear in the weak
scale, independently of the carrier frequency and bump centre at fixed radii. -/
theorem exists_initialCarrierLocalizedCauchy_uniform (c : Constants) {B : ℝ} (hB : 0 ≤ B)
    {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ L > 0, ∃ C₀ C₁ C₂ : ℝ≥0∞, C₀ < ∞ ∧ C₁ < ∞ ∧ C₂ < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity 45 (z j))
        auxPrice Q 45 a (7 * (L * weakScale S ^ 2)) ∧
        ∃ E : CarrierEntranceSlice c Q u a,
        ∀ (p : Space3) (β : ContDiffBump p), β.rIn = rIn → β.rOut = rOut →
        ∃ V : ReducedComponent → ModeDensity, ∃ G : ReducedRate → ModeDensity,
          (∀ j l, Measurable (V j l)) ∧ (∀ k l, Measurable (G k l)) ∧
          (∀ j, ModeConjugateSymmetric (V j)) ∧ (∀ k, ModeConjugateSymmetric (G k)) ∧
          (∀ j q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (V j) ≤ C₀ * ENNReal.ofReal (weakScale S ^ 2)) ∧
          (∀ k q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (G k) ≤ C₁ * ENNReal.ofReal (weakScale S)) ∧
          (∀ j q, q = 1 ∨ q = 2 → CarrierSlowBound Q q (G (0,j)) (C₂ * ENNReal.ofReal (weakScale S ^ 2))) ∧
          (∀ i j, G (i.succ,j) = phaseModeDerivative Q i (V j)) ∧
          E.AgreesOn V G (Metric.ball p β.rIn) := by
  obtain ⟨L,hL,C₀,C₁,C₂,hC₀,hC₁,hC₂,hSolve⟩ :=
    exists_initialCarrierLocalizedCauchy_uniform_with_shiftedMoments c hB hIn hOut
  refine ⟨L,hL,C₀,C₁,C₂,hC₀,hC₁,hC₂,hSolve.mono ?_⟩
  intro S hS Q u hu
  obtain ⟨z,hReal,hn,hPrice,_,hRead⟩ := hS Q u hu
  exact ⟨z,hReal,hn,hPrice,hRead⟩

/-- One fixed buffer gives a real extension of the same constrained harmonic
Cauchy data at every phase. Configuration and divided and mean velocity
prices are quadratic, and the full rate price is linear in the weak
scale, independently of the carrier frequency. -/
theorem exists_initialCarrierLocalizedCauchy (c : Constants) {B : ℝ} (hB : 0 ≤ B)
    {p : Space3} (β : ContDiffBump p) :
    ∃ L > 0, ∃ C₀ C₁ C₂ : ℝ≥0∞, C₀ < ∞ ∧ C₁ < ∞ ∧ C₂ < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity 45 (z j))
        auxPrice Q 45 a (7 * (L * weakScale S ^ 2)) ∧
        ∃ V : ReducedComponent → ModeDensity, ∃ G : ReducedRate → ModeDensity,
          (∀ j l, Measurable (V j l)) ∧ (∀ k l, Measurable (G k l)) ∧
          (∀ j, ModeConjugateSymmetric (V j)) ∧ (∀ k, ModeConjugateSymmetric (G k)) ∧
          (∀ j q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (V j) ≤ C₀ * ENNReal.ofReal (weakScale S ^ 2)) ∧
          (∀ k q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (G k) ≤ C₁ * ENNReal.ofReal (weakScale S)) ∧
          (∀ j q, q = 1 ∨ q = 2 → CarrierSlowBound Q q (G (0,j)) (C₂ * ENNReal.ofReal (weakScale S ^ 2))) ∧
          (∀ i j, G (i.succ,j) = phaseModeDerivative Q i (V j)) ∧
          ∀ t, ∃ y : Amp, ∃ Z : Development, CylinderInitialSlice c (a t) y Z ∧
            (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
            (∀ j x, x ∈ Metric.ball p β.rIn →
              evalMode Q (V j) t x = (carrierField Z j (-1,x) : ℂ)) ∧
            (∀ (k : ReducedRate) x, x ∈ Metric.ball p β.rIn →
              evalMode Q (G k) t x = (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ)) := by
  obtain ⟨L, hL, C₀, C₁, C₂, hC₀, hC₁, hC₂, h⟩ :=
    exists_initialCarrierLocalizedCauchy_uniform c hB β.rIn_pos β.rIn_lt_rOut
  refine ⟨L, hL, C₀, C₁, C₂, hC₀, hC₁, hC₂, h.mono ?_⟩
  intro S hS Q u hu
  obtain ⟨z, hz, hnz, hp, E, hLocal⟩ := hS Q u hu
  obtain ⟨V, G, hV, hG, hVr, hGr, hVn, hGn, hSlow, hGrad, hTrace⟩ := hLocal p β rfl rfl
  exact ⟨z, hz, hnz, hp, V, G, hV, hG, hVr, hGr, hVn, hGn, hSlow, hGrad, E.localizedTrace hTrace⟩


end QG.Scalar.Geometry.AuxiliaryPrice
