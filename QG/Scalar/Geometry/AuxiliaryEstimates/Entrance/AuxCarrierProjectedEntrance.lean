import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierSelectedLocalization
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialCarrierExtension
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedDuhamel

/-! Exact cutoff entrance for the localized constrained Einstein–scalar
carrier. No truncation is made in the initial Taylor source. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

private local instance cylinderEntranceTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem sourceOfMode_enorm (s : ℕ) {f : ModeDensity} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hf : modeSourceNorm s p f < ∞) :
    ‖(sourceOfMode hf : HarmonicLp p)‖ₑ = modeSourceNorm s p f := by
  rw [← modeSourceNorm_sourceDensity s, modeSourceNorm_congr_ae (sourceDensity_sourceOfMode hf)]

private theorem sourceToCylinder_mode_ae (s : ℕ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hn : modeSourceNorm s 2 f < ∞) :
    ⇑(sourceToCylinder s (sourceOfMode hn)) =ᵐ[phaseFrequencyMeasure]
      fun p => f p.1 p.2 := by
  refine (sourceToCylinder_ae s (sourceOfMode hn)).trans ?_
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (measurable_from_prod_countable_right (sourceDensity_measurable s (sourceOfMode hn)))
    (measurable_from_prod_countable_right hf))).mpr
    (Measure.ae_count_iff.mpr (sourceDensity_sourceOfMode hn))

/-- The same projected Cauchy profiles are compatible at every cutoff.
The first-rate slot uses its own physical gradient density. -/
theorem cylinderCut_entranceGradient (s n : ℕ) (Q : ℝ) (i : Axis)
    {V : ModeDensity} (hV : ∀ l, Measurable (V l)) (hV₂ : modeSourceNorm s 2 V < ∞)
    (hG₂ : modeSourceNorm s 2 (phaseModeDerivative Q i V) < ∞) :
    cylinderCut n (sourceToCylinder s (sourceOfMode hG₂)) =
      cylinderCutDerivative Q n i (cylinderCut n (sourceToCylinder s (sourceOfMode hV₂))) := by
  let v := sourceToCylinder s (sourceOfMode hV₂)
  let g := sourceToCylinder s (sourceOfMode hG₂)
  change cylinderCut n g = cylinderCutDerivative Q n i (cylinderCut n v)
  apply Lp.ext
  filter_upwards [cylinderCut_ae n g, cylinderCut_ae n v, sourceToCylinder_mode_ae s hV hV₂,
    sourceToCylinder_mode_ae s (phaseModeDerivative_measurable Q i hV) hG₂,
    cylinderCutDerivative_ae Q n i (cylinderCut n v)] with p hg hv hV' hG hd
  rw [hg, hd]
  classical
  by_cases hp : p ∈ cylinderCutSet n
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, hG, hv, Set.indicator_of_mem hp, hV']
    rfl
  · simp only [Set.indicator_of_notMem hp]

/-- The original order-45 periodic Newton graph, retained with its
physical reconstruction and its weak-scale price. -/
def CarrierEntranceGraph (Q S A : ℝ) (a : ℝ → Aux) : Prop :=
  ∃ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ A * weakScale S ^ 2 ∧
    a = reconstructedAux Q (fun j => graphDensity 45 (z j))

theorem CarrierEntranceGraph.mono {Q S A B : ℝ} {a : ℝ → Aux}
    (h : CarrierEntranceGraph Q S A a) (hAB : A ≤ B) : CarrierEntranceGraph Q S B a := by
  obtain ⟨z,hz,hbound,ha⟩ := h
  exact ⟨z,hz,hbound.trans (mul_le_mul_of_nonneg_right hAB (sq_nonneg _)),ha⟩

/-- The actual localized constrained entrance supplies a common small
Taylor source and compatible cylindrical data for all cutoffs. The same
Fourier profiles reconstruct the physical Cauchy traces on the buffer.
The same scale and constrained auxiliary graph serve every bump centre. -/
theorem exists_initialCarrierProjectedEntrance_of_stationaryWindow (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B : ℝ} (hB : 0 ≤ B) (W : CarrierStationaryWindow c B)
    {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ C₀ C₁ C₂ : ℝ≥0∞, C₀ < ∞ ∧ C₁ < ∞ ∧ C₂ < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ a₀ : ℝ → Aux, ∃ E : CarrierEntranceSlice c Q u a₀,
        auxPrice Q 45 a₀ (A * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S A a₀ ∧
        selectedCarrierEntrance (S := S) (Q := Q) W u = some (a₀, E.development) ∧
        ∀ (p : Space3) (β : ContDiffBump p),
        β.rIn = rIn → β.rOut = rOut →
      ∃ V : ReducedComponent → ModeDensity, ∃ G : ReducedRate → ModeDensity,
        (∀ j l, Measurable (V j l)) ∧ (∀ k l, Measurable (G k l)) ∧
        (∀ j, ModeConjugateSymmetric (V j)) ∧ (∀ k, ModeConjugateSymmetric (G k)) ∧
        (∀ j q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (V j) ≤ C₀ * ENNReal.ofReal (weakScale S ^ 2)) ∧
        (∀ k q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (G k) ≤ C₁ * ENNReal.ofReal (weakScale S)) ∧
        (∀ j q, q = 1 ∨ q = 2 → CarrierSlowBound Q q (G (0,j)) (C₂ * ENNReal.ofReal (weakScale S ^ 2))) ∧
        E.AgreesOn V G (ball p β.rIn) ∧
        (∀ j m, MemLp (cylinderWeightedMode m (V j)) 2 phaseFrequencyMeasure) ∧
        ∃ a : ReducedComponent → HarmonicLp 1, ∃ z₀ : ReducedComponent → CylinderL2,
          ∃ v₀ : ReducedRate → CylinderL2,
            (∀ j l, sourceDensity 45 (a j) l =ᵐ[volume] V j l) ∧
            (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun x => V j x.1 x.2) ∧
            (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun x => G k x.1 x.2) ∧
            (∀ k m, MemLp (cylinderWeightedMode m (fun l k' => v₀ k (l,k'))) 2
              phaseFrequencyMeasure) ∧
            P.Fits 45 a ∧ M.Fits 45 a ∧ ‖cylinderMassSource M 45 a‖ < 1 / 2 ∧
            ∀ n (i : Axis) (j : ReducedComponent),
              cylinderCut n (v₀ (i.succ,j)) = cylinderCutDerivative Q n i (cylinderCut n (z₀ j)) := by
  obtain ⟨L, hL, C₀, C₁, C₂, hC₀, hC₁, hC₂, hData⟩ := exists_initialCarrierLocalizedCauchy_of_stationaryWindow c hB W hIn hOut
  obtain ⟨r, hr, hnear⟩ := Metric.mem_nhds_iff.mp (eventually_cylinderCompressed_nearFlat P M 45)
  have hscale : ∀ᶠ S in atTop, C₀.toReal * weakScale S ^ 2 < r := by
    have h := (tendsto_const_nhds (x := C₀.toReal)).mul (weakScale_tendsto_zero.pow 2)
    have h' : Tendsto (fun S => C₀.toReal * weakScale S ^ 2) atTop (𝓝 0) := by simpa using h
    exact h'.eventually_lt_const hr
  refine ⟨7 * L, by positivity, C₀, C₁, C₂, hC₀, hC₁, hC₂, ?_⟩
  filter_upwards [hData, hscale] with S hDataS hscaleS
  intro Q u hu
  obtain ⟨Z, hZ, hZn, hA, _, E, hSelected, hLocal⟩ := hDataS Q u hu
  have hAux : auxPrice Q 45 (reconstructedAux Q (fun j => graphDensity 45 (Z j)))
      ((7 * L) * weakScale S ^ 2) := by simpa only [mul_assoc] using hA
  have hGraph : CarrierEntranceGraph Q S (7 * L)
      (reconstructedAux Q (fun j => graphDensity 45 (Z j))) :=
    CarrierEntranceGraph.mono ⟨Z,hZ,hZn,rfl⟩ (by linarith [hL.le])
  refine ⟨reconstructedAux Q (fun j => graphDensity 45 (Z j)), E, hAux, hGraph, hSelected, ?_⟩
  intro p β hβIn hβOut
  obtain ⟨V, G, hV, hG, hVr, hGr, hVn, hGn, hSlow, hComp, hVHigh, hHigh, hTraces⟩ :=
    hLocal p β hβIn hβOut
  have hVtop (j : ReducedComponent) (q : ℝ≥0∞) (hq : q = 1 ∨ q = 2) :
      modeSourceNorm 45 q (V j) < ∞ :=
    (hVn j q hq).trans_lt (ENNReal.mul_lt_top hC₀ ENNReal.ofReal_lt_top)
  have hGtop (k : ReducedRate) : modeSourceNorm 45 2 (G k) < ∞ :=
    (hGn k 2 (Or.inr rfl)).trans_lt (ENNReal.mul_lt_top hC₁ ENNReal.ofReal_lt_top)
  let a (j : ReducedComponent) : HarmonicLp 1 := sourceOfMode (hVtop j 1 (Or.inl rfl))
  let z₀ (j : ReducedComponent) := sourceToCylinder 45 (sourceOfMode (hVtop j 2 (Or.inr rfl)))
  let v₀ (k : ReducedRate) := sourceToCylinder 45 (sourceOfMode (hGtop k))
  have hb (j : ReducedComponent) : ‖a j‖ ≤ C₀.toReal * weakScale S ^ 2 := by
    have h := ENNReal.toReal_mono (ENNReal.mul_lt_top hC₀ ENNReal.ofReal_lt_top).ne (hVn j 1 (Or.inl rfl))
    rw [← sourceOfMode_enorm 45 (hVtop j 1 (Or.inl rfl)), toReal_enorm,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h
    exact h
  have hball : a ∈ ball 0 r := by
    rw [mem_ball, dist_zero_right]
    exact ((pi_norm_le_iff_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))).mpr hb).trans_lt hscaleS
  obtain ⟨hp, hm, hmass⟩ := hnear hball
  have hv (k : ReducedRate) := sourceToCylinder_mode_ae 45 (hG k) (hGtop k)
  have hWeighted (k : ReducedRate) (m : ℕ) :
      MemLp (cylinderWeightedMode m (fun l k' => v₀ k (l,k'))) 2 phaseFrequencyMeasure := by
    have he : cylinderWeightedMode m (fun l k' => v₀ k (l,k')) =ᵐ[phaseFrequencyMeasure]
        cylinderWeightedMode m (G k) := by
      filter_upwards [hv k] with x hx
      exact congrArg
        (fun y : ℂ => (((1 + (x.1 : ℝ) ^ 2 + ‖x.2‖ ^ 2) ^ m : ℝ) : ℂ) * y) hx
    exact (eLpNorm_congr_ae he).trans_lt (hHigh k m)
  refine ⟨V, G, hV, hG, hVr, hGr, hVn, hGn, hSlow, hTraces, hVHigh, a, z₀, v₀,
    fun j l => sourceDensity_sourceOfMode _ l, fun j => sourceToCylinder_mode_ae _ (hV j) _,
    hv, hWeighted, hp, hm, hmass, ?_⟩
  intro n i j
  have h₁ : modeSourceNorm 45 2 (phaseModeDerivative Q i (V j)) < ∞ := hComp i j ▸ hGtop (i.succ,j)
  have he : v₀ (i.succ,j) = sourceToCylinder 45 (sourceOfMode h₁) := by
    apply Lp.ext
    filter_upwards [sourceToCylinder_mode_ae 45 (hG (i.succ,j)) (hGtop (i.succ,j)),
      sourceToCylinder_mode_ae 45 (phaseModeDerivative_measurable Q i (hV j)) h₁] with x hg hd
    change v₀ (i.succ,j) x = _ at hg
    rw [hg, hd, hComp i j]
  rw [he]
  exact cylinderCut_entranceGradient 45 n Q i (hV j) _ h₁

theorem exists_initialCarrierProjectedEntrance_uniform_with_cylinderMoments (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B : ℝ} (hB : 0 ≤ B)
    {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ C₀ C₁ C₂ : ℝ≥0∞, C₀ < ∞ ∧ C₁ < ∞ ∧ C₂ < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ a₀ : ℝ → Aux, ∃ E : CarrierEntranceSlice c Q u a₀,
        auxPrice Q 45 a₀ (A * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S A a₀ ∧
        ∀ (p : Space3) (β : ContDiffBump p),
        β.rIn = rIn → β.rOut = rOut →
      ∃ V : ReducedComponent → ModeDensity, ∃ G : ReducedRate → ModeDensity,
        (∀ j l, Measurable (V j l)) ∧ (∀ k l, Measurable (G k l)) ∧
        (∀ j, ModeConjugateSymmetric (V j)) ∧ (∀ k, ModeConjugateSymmetric (G k)) ∧
        (∀ j q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (V j) ≤ C₀ * ENNReal.ofReal (weakScale S ^ 2)) ∧
        (∀ k q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (G k) ≤ C₁ * ENNReal.ofReal (weakScale S)) ∧
        (∀ j q, q = 1 ∨ q = 2 → CarrierSlowBound Q q (G (0,j)) (C₂ * ENNReal.ofReal (weakScale S ^ 2))) ∧
        E.AgreesOn V G (ball p β.rIn) ∧
        (∀ j m, MemLp (cylinderWeightedMode m (V j)) 2 phaseFrequencyMeasure) ∧
        ∃ a : ReducedComponent → HarmonicLp 1, ∃ z₀ : ReducedComponent → CylinderL2,
          ∃ v₀ : ReducedRate → CylinderL2,
            (∀ j l, sourceDensity 45 (a j) l =ᵐ[volume] V j l) ∧
            (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun x => V j x.1 x.2) ∧
            (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun x => G k x.1 x.2) ∧
            (∀ k m, MemLp (cylinderWeightedMode m (fun l k' => v₀ k (l,k'))) 2
              phaseFrequencyMeasure) ∧
            P.Fits 45 a ∧ M.Fits 45 a ∧ ‖cylinderMassSource M 45 a‖ < 1 / 2 ∧
            ∀ n (i : Axis) (j : ReducedComponent),
              cylinderCut n (v₀ (i.succ,j)) = cylinderCutDerivative Q n i (cylinderCut n (z₀ j)) := by
  obtain ⟨A, hA, C₀, C₁, C₂, hC₀, hC₁, hC₂, hSelect⟩ :=
    exists_initialCarrierProjectedEntrance_of_stationaryWindow c P M hB (carrierStationaryWindow c B hB) hIn hOut
  refine ⟨A, hA, C₀, C₁, C₂, hC₀, hC₁, hC₂, hSelect.mono ?_⟩
  intro S hS Q u hu
  obtain ⟨a₀, E, hAux, hGraph, _, hLocal⟩ := hS Q u hu
  exact ⟨a₀, E, hAux, hGraph, hLocal⟩

theorem exists_initialCarrierProjectedEntrance_uniform (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B : ℝ} (hB : 0 ≤ B)
    {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ C₀ C₁ C₂ : ℝ≥0∞, C₀ < ∞ ∧ C₁ < ∞ ∧ C₂ < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ a₀ : ℝ → Aux, ∃ E : CarrierEntranceSlice c Q u a₀,
        auxPrice Q 45 a₀ (A * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S A a₀ ∧
        ∀ (p : Space3) (β : ContDiffBump p),
        β.rIn = rIn → β.rOut = rOut →
      ∃ V : ReducedComponent → ModeDensity, ∃ G : ReducedRate → ModeDensity,
        (∀ j l, Measurable (V j l)) ∧ (∀ k l, Measurable (G k l)) ∧
        (∀ j, ModeConjugateSymmetric (V j)) ∧ (∀ k, ModeConjugateSymmetric (G k)) ∧
        (∀ j q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (V j) ≤ C₀ * ENNReal.ofReal (weakScale S ^ 2)) ∧
        (∀ k q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (G k) ≤ C₁ * ENNReal.ofReal (weakScale S)) ∧
        (∀ j q, q = 1 ∨ q = 2 → CarrierSlowBound Q q (G (0,j)) (C₂ * ENNReal.ofReal (weakScale S ^ 2))) ∧
        E.AgreesOn V G (ball p β.rIn) ∧
        ∃ a : ReducedComponent → HarmonicLp 1, ∃ z₀ : ReducedComponent → CylinderL2,
          ∃ v₀ : ReducedRate → CylinderL2,
            (∀ j l, sourceDensity 45 (a j) l =ᵐ[volume] V j l) ∧
            (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun x => V j x.1 x.2) ∧
            (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun x => G k x.1 x.2) ∧
            P.Fits 45 a ∧ M.Fits 45 a ∧ ‖cylinderMassSource M 45 a‖ < 1 / 2 ∧
            ∀ n (i : Axis) (j : ReducedComponent),
              cylinderCut n (v₀ (i.succ,j)) = cylinderCutDerivative Q n i (cylinderCut n (z₀ j)) := by
  obtain ⟨A, hA, C₀, C₁, C₂, hC₀, hC₁, hC₂, hSolve⟩ :=
    exists_initialCarrierProjectedEntrance_uniform_with_cylinderMoments c P M hB hIn hOut
  refine ⟨A, hA, C₀, C₁, C₂, hC₀, hC₁, hC₂, hSolve.mono ?_⟩
  intro S hS Q u hu
  obtain ⟨a₀, E, hPrice, hGraph, hLocal⟩ := hS Q u hu
  refine ⟨a₀, E, hPrice, hGraph, ?_⟩
  intro p β hβi hβo
  obtain ⟨V, G, hV, hG, hVr, hGr, hVn, hGn, hSlow, hTrace, _,
    a, z₀, v₀, ha, hz, hv, _, hFit⟩ := hLocal p β hβi hβo
  exact ⟨V, G, hV, hG, hVr, hGr, hVn, hGn, hSlow, hTrace,
    a, z₀, v₀, ha, hz, hv, hFit⟩

/-- The actual localized constrained entrance supplies a common small
Taylor source and compatible cylindrical data for all cutoffs. The same
Fourier profiles reconstruct the physical Cauchy traces on the buffer. -/
theorem exists_initialCarrierProjectedEntrance (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B : ℝ} (hB : 0 ≤ B)
    {p : Space3} (β : ContDiffBump p) :
    ∃ C₀ C₁ C₂ : ℝ≥0∞, C₀ < ∞ ∧ C₁ < ∞ ∧ C₂ < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ V : ReducedComponent → ModeDensity, ∃ G : ReducedRate → ModeDensity,
        (∀ j l, Measurable (V j l)) ∧ (∀ k l, Measurable (G k l)) ∧
        (∀ j, ModeConjugateSymmetric (V j)) ∧ (∀ k, ModeConjugateSymmetric (G k)) ∧
        (∀ j q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (V j) ≤ C₀ * ENNReal.ofReal (weakScale S ^ 2)) ∧
        (∀ k q, q = 1 ∨ q = 2 → modeSourceNorm 45 q (G k) ≤ C₁ * ENNReal.ofReal (weakScale S)) ∧
        (∀ j q, q = 1 ∨ q = 2 → CarrierSlowBound Q q (G (0,j)) (C₂ * ENNReal.ofReal (weakScale S ^ 2))) ∧
        (∃ a₀ : ℝ → Aux, ∀ t, ∃ y : Amp, ∃ Z : Development, CylinderInitialSlice c (a₀ t) y Z ∧
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
          (∀ j x, x ∈ ball p β.rIn → evalMode Q (V j) t x = (carrierField Z j (-1,x) : ℂ)) ∧
          (∀ (k : ReducedRate) x, x ∈ ball p β.rIn →
            evalMode Q (G k) t x = (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ))) ∧
        ∃ a : ReducedComponent → HarmonicLp 1, ∃ z₀ : ReducedComponent → CylinderL2,
          ∃ v₀ : ReducedRate → CylinderL2,
            (∀ j l, sourceDensity 45 (a j) l =ᵐ[volume] V j l) ∧
            (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun x => V j x.1 x.2) ∧
            (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun x => G k x.1 x.2) ∧
            P.Fits 45 a ∧ M.Fits 45 a ∧ ‖cylinderMassSource M 45 a‖ < 1 / 2 ∧
            ∀ n (i : Axis) (j : ReducedComponent),
              cylinderCut n (v₀ (i.succ,j)) = cylinderCutDerivative Q n i (cylinderCut n (z₀ j)) := by
  obtain ⟨_, _, C₀, C₁, C₂, hC₀, hC₁, hC₂, h⟩ :=
    exists_initialCarrierProjectedEntrance_uniform c P M hB β.rIn_pos β.rIn_lt_rOut
  refine ⟨C₀, C₁, C₂, hC₀, hC₁, hC₂, h.mono ?_⟩
  intro S hS Q u hu
  obtain ⟨a₀, E, _, _, hLocal⟩ := hS Q u hu
  obtain ⟨V, G, hV, hG, hVr, hGr, hVn, hGn, hSlow, hTraces, hProj⟩ := hLocal p β rfl rfl
  exact ⟨V, G, hV, hG, hVr, hGr, hVn, hGn, hSlow, ⟨a₀, E.localizedTrace hTraces⟩, hProj⟩


end QG.Scalar.Geometry.AuxiliaryPrice
