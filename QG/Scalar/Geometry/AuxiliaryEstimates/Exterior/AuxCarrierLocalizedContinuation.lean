import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedContinuation
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedOrderTwoEntrance

/-! The constrained localized Cauchy input on the continued cutoff flow. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private reducedMetric_zero_diagonal from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

open private cylinder_ae_of_mode from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout

private def symmetricComponent : ReducedComponent → ReducedComponent
  | .inl (i,j) => .inl (min i j,max i j)
  | .inr u => .inr u

private theorem symmetricComponent_swap (i j : Index) :
    symmetricComponent (.inl (i,j)) = symmetricComponent (.inl (j,i)) := by
  simp only [symmetricComponent, min_comm i j, max_comm i j]

private theorem carrierField_symmetricComponent {c : Constants} {a : Aux} {y : Amp}
    {Z : Development} (h : CylinderInitialSlice c a y Z) (j : ReducedComponent) :
    carrierField Z (symmetricComponent j) = carrierField Z j := by
  have hFlat : flat4.IsSymm := by
    have hD : flat4 = Matrix.diagonal (Fin.cases (-1 : ℝ) (fun _ => 1)) := by
      have hZ : (Matrix.of (fun _ _ => (0 : ℝ)) : Tensor) = 0 := by ext; rfl
      simpa only [flat4, reducedMetric, Pi.zero_apply, hZ, add_zero] using reducedMetric_zero_diagonal
    rw [hD]
    exact Matrix.isSymm_diagonal _
  rcases j with ⟨i,j⟩ | j
  · rcases le_total i j with hij | hji
    · simp only [symmetricComponent, min_eq_left hij, max_eq_right hij]
    · funext p
      simp only [symmetricComponent, min_eq_right hji, max_eq_left hji, carrierField, Sum.elim_inl]
      rw [(h.symmetric p).apply j i, hFlat.apply j i]
  · rfl

/-- Fourier entrance prices of the same localized data used in the cutoff continuation. -/
structure CarrierLocalizedEntrancePrices (S Q B : ℝ)
    (a : ReducedComponent → HarmonicLp 1)
    (z₀ : ReducedComponent → CylinderL2) (v₀ : ReducedRate → CylinderL2)
    (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity) : Prop where
  configuration : ∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun q => sourceDensity 2 (a j) q.1 q.2
  original : ∀ j, modeSourceNorm 45 1 (V j) ≤ ENNReal.ofReal B * ENNReal.ofReal ((weakScale S)^2)
  slow : ∀ j, CarrierSlowBound Q 1 (G (0,j)) (ENNReal.ofReal B * ENNReal.ofReal ((weakScale S)^2))
  rate : ∀ k, modeSourceNorm 1 1 (G k) ≤ ENNReal.ofReal (B * weakScale S)
  gradient : ∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
    phaseModeDerivative Q i (sourceDensity 2 (a j)) l
  gradient_high : ∀ (i : Axis) j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => v₀ (i.succ,j) (l,ξ)))
    2 phaseFrequencyMeasure ≤ ENNReal.ofReal B
  cutoff_gradient : ∀ n (i : Axis) j, cylinderCut n (v₀ (i.succ,j)) =
    cylinderCutDerivative Q n i (cylinderCut n (z₀ j))
  /-- Every fixed ordinary cylindrical Sobolev order of the initial rates. -/
  cylinder_high : ∀ k m, MemLp (cylinderWeightedMode m (fun l ξ => v₀ k (l,ξ))) 2
    phaseFrequencyMeasure
  /-- Every fixed ordinary cylindrical Sobolev order of the frozen configuration. -/
  configuration_high : ∀ j m, MemLp (cylinderWeightedMode m (sourceDensity 2 (a j))) 2
    phaseFrequencyMeasure

set_option maxRecDepth 6500 in
set_option maxHeartbeats 18000000 in
/-- For the original localized Cauchy data, each sufficiently large
cutoff reaches the common signed slab. Metric slots use a single
representative for each symmetric pair, preserving all physical traces
on the inner buffer and all original entrance prices and compatibility.
The scale, cutoff threshold and constrained auxiliary graph precede the
choice of bump centre, as do the constrained phasewise amplitude and metric. -/
theorem eventually_exists_carrierCutoff_reached_and_priced_of_stationaryWindow (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B T : ℝ} (hB : 0 ≤ B) (W : CarrierStationaryWindow c B) (hT : 0 < T)
    {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ B' A : ℝ, 0 ≤ B' ∧ 0 ≤ A ∧ ∀ᶠ S : ℝ in atTop,
    ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∃ N : ℕ, ∀ d : CarrierData, CarrierInput S Q B d →
    ∃ a₀ : ℝ → Aux, ∃ E : CarrierEntranceSlice c Q d a₀,
    auxPrice Q 45 a₀ (A * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S A a₀ ∧
    selectedCarrierEntrance (S := S) (Q := Q) W d = some (a₀, E.development) ∧
    ∀ (p : Space3) (β : ContDiffBump p), β.rIn = rIn → β.rOut = rOut →
    let ε := S ^ (-1/2000 : ℝ)
    let μ := weakScale S
    let cap := S ^ (1/100 : ℝ)
    ∃ (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity)
      (a : ReducedComponent → HarmonicLp 1) (z₀ : ReducedComponent → CylinderL2)
      (v₀ : ReducedRate → CylinderL2),
      (∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V j l) ∧
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) ∧
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) ∧
      (∀ j, ‖a j‖ ≤ B'*μ) ∧
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (B'*μ^2)) ∧
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => v₀ k (l,ξ)) ≤ ENNReal.ofReal (B'*μ)) ∧
      (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun q => V j q.1 q.2) ∧
      (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun q => G k q.1 q.2) ∧
      (∀ n (i : Axis) j, cylinderCut n (v₀ (i.succ,j)) =
        cylinderCutDerivative Q n i (cylinderCut n (z₀ j))) ∧
      E.AgreesOn V G (ball p β.rIn) ∧
      CarrierLocalizedEntrancePrices S Q B' a z₀ v₀ V G ∧
      ∀ n ≥ N, ∃ u : ℝ → CylinderReducedState,
        u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
        ∀ t ∈ Ioo (-T) T,
          let Z := configurationSources 2 n a (u t)
          let E := Real.sqrt (carrierSymmetricEnergySq ε 5 n (cylinderUndividedTimeTail P M 2 Z)
            (fun k => u t (.inr k)))
          let H := B'*μ^2 + carrierReachedConfigurationHigh ε 5 n (u t)
          HasDerivAt u (cylinderCompressedField P M 2 n Q a (u t)) t ∧
          (u t).FourierReal ∧ (u t).MetricSymmetric ∧ P.Fits 2 Z ∧ M.Fits 2 Z ∧
          ‖cylinderMassSource M 2 Z‖ ≤ 1/2 ∧
          (∑ b, ∑ k, ‖cylinderUndividedTimeTail P M 2 Z b k‖) ≤ 1/2 ∧
          (∀ k, cylinderCut n (u t k) = u t k) ∧
          (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
            cylinderCutDerivative Q n i (u t (.inl j))) ∧
          E ≤ cap*μ/2 ∧ H ≤ cap*μ^2/2 := by
  obtain ⟨A,hA,C₀,Cg,C₁,hC₀,hCg,hC₁,hData⟩ := exists_initialCarrierProjectedEntrance_of_stationaryWindow c P M hB W hIn hOut
  let B' := max C₀.toReal (max Cg.toReal C₁.toReal)
  have hB' : 0 ≤ B' := ENNReal.toReal_nonneg.trans (le_max_left _ _)
  have hLift (C : ℝ≥0∞) (hC : C < ∞) (hCB : C.toReal ≤ B') {w : ℝ} (hw : 0 ≤ w) :
      C * ENNReal.ofReal w ≤ ENNReal.ofReal (B'*w) := by
    rw [← ENNReal.ofReal_toReal hC.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCB hw)
  have hContinue := eventually_exists_carrierCutoff_reached_orderTen P M (s := 2)
    (by decide) (by decide) hT hB' hB' hC₀ hC₁
  refine ⟨B',A,hB',hA,?_⟩
  filter_upwards [hData,hContinue,eventually_gt_atTop (1 : ℝ),
    weakScale_tendsto_zero.eventually_lt_const zero_lt_one] with S hData hContinue hS hμ₁
  intro Q hSQ hQmax
  obtain ⟨N, hCutoff⟩ := eventually_atTop.1 (hContinue Q hSQ hQmax)
  refine ⟨N, ?_⟩
  intro d hd
  obtain ⟨a₀, E, hAux, hGraph, hSelected, hLocal⟩ := hData Q d hd
  refine ⟨a₀, E, hAux, hGraph, hSelected, ?_⟩
  intro p β hβIn hβOut ε μ cap
  have hε : 0 < ε := Real.rpow_pos_of_pos (zero_lt_one.trans hS) _
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS.le (by norm_num)
  have hμ := weakScale_nonneg hS.le
  obtain ⟨V₀,G₀,hV₀,hG₀,hVr₀,hGr₀,hVn,hGn,hSlow,hTrace,hVHigh,_,z,v,_,hz,hv,hHigh,_,_,_,hComp⟩ :=
    hLocal p β hβIn hβOut
  let V := V₀ ∘ symmetricComponent
  let G (k : ReducedRate) := G₀ (k.1,symmetricComponent k.2)
  let z₀ := z ∘ symmetricComponent
  let v₀ (k : ReducedRate) := v (k.1,symmetricComponent k.2)
  have hz₀ j : ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun q => V j q.1 q.2 := hz _
  have hv₀ k : ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun q => G k q.1 q.2 := hv _
  have hComp' n (i : Axis) j : cylinderCut n (v₀ (i.succ,j)) =
      cylinderCutDerivative Q n i (cylinderCut n (z₀ j)) := hComp n i _
  have hV' j l : Measurable (V j l) := hV₀ _ l
  have hG' k l : Measurable (G k l) := hG₀ _ l
  have hVn' j : modeSourceNorm 45 2 (V j) ≤ ENNReal.ofReal (B'*μ^2) :=
    (hVn _ 2 (Or.inr rfl)).trans (hLift C₀ hC₀ (le_max_left _ _) (sq_nonneg _))
  have hGn' k q (hq : q = 1 ∨ q = 2) : modeSourceNorm 45 q (G k) ≤ ENNReal.ofReal (B'*μ) :=
    (hGn _ q hq).trans (hLift Cg hCg ((le_max_left _ _).trans (le_max_right _ _)) hμ)
  obtain ⟨a,ha,haR,haS,hvR,hvS,hzₐ,haN,haM,haH,hvH,hGrad,hGradH⟩ :=
    exists_carrierOrderTwoEntrance V G z₀ v₀ hε hε₁ hμ hμ₁.le hB' hV' hG'
      (fun j => hVr₀ _) (fun k => hGr₀ _)
      (fun i j => congrArg V₀ (symmetricComponent_swap i j))
      (fun b i j => congrArg (fun j => G₀ (b,j)) (symmetricComponent_swap i j))
      hz₀ hv₀ (fun j => (hVn _ 1 (Or.inl rfl)).trans
        (hLift C₀ hC₀ (le_max_left _ _) (sq_nonneg _))) hVn' (fun k => hGn' k 2 (Or.inr rfl)) hComp'
  have hV₁ (j : ReducedComponent) := (hVn (symmetricComponent j) 1 (Or.inl rfl)).trans
    (hLift C₀ hC₀ (le_max_left _ _) (sq_nonneg _))
  have hG₁ (k : ReducedRate) := (modeSourceNorm_order_mono (show 1 ≤ 45 by decide) 1 _).trans
    (hGn' k 1 (Or.inl rfl))
  have hMul : ENNReal.ofReal B' * ENNReal.ofReal (μ^2) = ENNReal.ofReal (B'*μ^2) := by
    exact (ENNReal.ofReal_mul hB').symm
  have hSlow' j : CarrierSlowBound Q 1 (G (0,j)) (ENNReal.ofReal B' * ENNReal.ofReal (μ^2)) := by
    obtain ⟨hDiv,hMean⟩ := (carrierSlowBound_iff.mp (hSlow (symmetricComponent j) 1 (Or.inl rfl)))
    have hBound := hLift C₁ hC₁ ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg μ)
    rw [hMul]
    exact carrierSlowBound_iff.mpr ⟨hDiv.trans hBound,hMean.trans hBound⟩
  have hConfigHigh (j : ReducedComponent) (m : ℕ) :
      MemLp (cylinderWeightedMode m (sourceDensity 2 (a j))) 2 phaseFrequencyMeasure := by
    have hDensity := cylinder_ae_of_mode (sourceDensity_measurable 2 (a j)) (hV' j) (ha j)
    have hWeighted : cylinderWeightedMode m (sourceDensity 2 (a j)) =ᵐ[phaseFrequencyMeasure]
        cylinderWeightedMode m (V j) := by
      filter_upwards [hDensity] with x hx
      simp only [cylinderWeightedMode, hx]
    exact (eLpNorm_congr_ae hWeighted).trans_lt (hVHigh (symmetricComponent j) m)
  refine ⟨V,G,a,z₀,v₀,ha,haR,haS,haN,haH,hvH,hz₀,hv₀,hComp',?_,?_,?_⟩
  · intro t
    refine ⟨fun j x hx => ?_,fun k x hx => ?_⟩
    · simpa only [V, Function.comp_apply, carrierField_symmetricComponent (E.slice t)] using
        (hTrace t).1 (symmetricComponent j) x hx
    · simpa only [G, carrierField_symmetricComponent (E.slice t)] using
        (hTrace t).2 (k.1,symmetricComponent k.2) x hx
  · exact ⟨hzₐ,fun j => (hV₁ j).trans_eq hMul.symm,hSlow',hG₁,hGrad,hGradH,hComp',
      (fun k m => hHigh (k.1,symmetricComponent k.2) m),hConfigHigh⟩
  · intro n hn
    refine hCutoff n hn a z₀ v₀ V G hV' hG' haR haS hvR hvS hzₐ hz₀ hv₀ haN haM haH hvH
      (fun j => hVn _ 1 (Or.inl rfl)) hVn' (fun j => hSlow _ 1 (Or.inl rfl)) ?_
      hG₁ hGrad hGradH (fun j i => hComp' n i j)
    intro j
    obtain ⟨hDiv,hMean⟩ := (carrierSlowBound_iff.mp (hSlow (symmetricComponent j) 2 (Or.inr rfl)))
    have hBound := hLift C₁ hC₁ ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg μ)
    exact carrierSlowBound_iff.mpr ⟨hDiv.trans hBound,hMean.trans hBound⟩

theorem eventually_exists_carrierCutoff_reached_and_priced_of_localized_input_uniform (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B T : ℝ} (hB : 0 ≤ B) (hT : 0 < T)
    {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ B' A : ℝ, 0 ≤ B' ∧ 0 ≤ A ∧ ∀ᶠ S : ℝ in atTop,
    ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∃ N : ℕ, ∀ d : CarrierData, CarrierInput S Q B d →
    ∃ a₀ : ℝ → Aux, ∃ E : CarrierEntranceSlice c Q d a₀,
    auxPrice Q 45 a₀ (A * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S A a₀ ∧
    ∀ (p : Space3) (β : ContDiffBump p), β.rIn = rIn → β.rOut = rOut →
    let ε := S ^ (-1/2000 : ℝ)
    let μ := weakScale S
    let cap := S ^ (1/100 : ℝ)
    ∃ (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity)
      (a : ReducedComponent → HarmonicLp 1) (z₀ : ReducedComponent → CylinderL2)
      (v₀ : ReducedRate → CylinderL2),
      (∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V j l) ∧
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) ∧
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) ∧
      (∀ j, ‖a j‖ ≤ B'*μ) ∧
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (B'*μ^2)) ∧
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => v₀ k (l,ξ)) ≤ ENNReal.ofReal (B'*μ)) ∧
      (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun q => V j q.1 q.2) ∧
      (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun q => G k q.1 q.2) ∧
      (∀ n (i : Axis) j, cylinderCut n (v₀ (i.succ,j)) =
        cylinderCutDerivative Q n i (cylinderCut n (z₀ j))) ∧
      E.AgreesOn V G (ball p β.rIn) ∧
      CarrierLocalizedEntrancePrices S Q B' a z₀ v₀ V G ∧
      ∀ n ≥ N, ∃ u : ℝ → CylinderReducedState,
        u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
        ∀ t ∈ Ioo (-T) T,
          let Z := configurationSources 2 n a (u t)
          let E := Real.sqrt (carrierSymmetricEnergySq ε 5 n (cylinderUndividedTimeTail P M 2 Z)
            (fun k => u t (.inr k)))
          let H := B'*μ^2 + carrierReachedConfigurationHigh ε 5 n (u t)
          HasDerivAt u (cylinderCompressedField P M 2 n Q a (u t)) t ∧
          (u t).FourierReal ∧ (u t).MetricSymmetric ∧ P.Fits 2 Z ∧ M.Fits 2 Z ∧
          ‖cylinderMassSource M 2 Z‖ ≤ 1/2 ∧
          (∑ b, ∑ k, ‖cylinderUndividedTimeTail P M 2 Z b k‖) ≤ 1/2 ∧
          (∀ k, cylinderCut n (u t k) = u t k) ∧
          (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
            cylinderCutDerivative Q n i (u t (.inl j))) ∧
          E ≤ cap*μ/2 ∧ H ≤ cap*μ^2/2 := by
  obtain ⟨B', A, hB', hA, hSelect⟩ :=
    eventually_exists_carrierCutoff_reached_and_priced_of_stationaryWindow c P M hB (carrierStationaryWindow c B hB) hT hIn hOut
  refine ⟨B', A, hB', hA, hSelect.mono ?_⟩
  intro S hS Q hSQ hQ
  obtain ⟨N, hN⟩ := hS Q hSQ hQ
  refine ⟨N, ?_⟩
  intro d hd
  obtain ⟨a₀, E, hAux, hGraph, _, hLocal⟩ := hN d hd
  exact ⟨a₀, E, hAux, hGraph, hLocal⟩

set_option maxRecDepth 6500 in
set_option maxHeartbeats 18000000 in
/-- For the original localized Cauchy data, each sufficiently large
cutoff reaches the common signed slab. Metric slots use a single
representative for each symmetric pair, preserving all physical traces
on the inner buffer and all original entrance prices and compatibility. -/
theorem eventually_exists_carrierCutoff_reached_and_priced_of_localized_input (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B T : ℝ} (hB : 0 ≤ B) (hT : 0 < T)
    {p : Space3} (β : ContDiffBump p) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ᶠ S : ℝ in atTop,
    ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∀ d : CarrierData, CarrierInput S Q B d →
    let ε := S ^ (-1/2000 : ℝ)
    let μ := weakScale S
    let cap := S ^ (1/100 : ℝ)
    ∃ (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity)
      (a : ReducedComponent → HarmonicLp 1) (z₀ : ReducedComponent → CylinderL2)
      (v₀ : ReducedRate → CylinderL2),
      (∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V j l) ∧
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) ∧
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) ∧
      (∀ j, ‖a j‖ ≤ B'*μ) ∧
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (B'*μ^2)) ∧
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => v₀ k (l,ξ)) ≤ ENNReal.ofReal (B'*μ)) ∧
      (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun q => V j q.1 q.2) ∧
      (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun q => G k q.1 q.2) ∧
      (∀ n (i : Axis) j, cylinderCut n (v₀ (i.succ,j)) =
        cylinderCutDerivative Q n i (cylinderCut n (z₀ j))) ∧
      (∃ a₀ : ℝ → Aux, ∀ t, ∃ y : Amp, ∃ Z : Development, CylinderInitialSlice c (a₀ t) y Z ∧
        (∀ i, position y i = alongCarrier Q t (d.q i) ∧ velocity y i = alongCarrier Q t (d.p i)) ∧
        (∀ j x, x ∈ ball p β.rIn → evalMode Q (V j) t x = (carrierField Z j (-1,x) : ℂ)) ∧
        (∀ (k : ReducedRate) x, x ∈ ball p β.rIn →
          evalMode Q (G k) t x = (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ))) ∧
      CarrierLocalizedEntrancePrices S Q B' a z₀ v₀ V G ∧
      ∀ᶠ n : ℕ in atTop, ∃ u : ℝ → CylinderReducedState,
        u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
        ∀ t ∈ Ioo (-T) T,
          let Z := configurationSources 2 n a (u t)
          let E := Real.sqrt (carrierSymmetricEnergySq ε 5 n (cylinderUndividedTimeTail P M 2 Z)
            (fun k => u t (.inr k)))
          let H := B'*μ^2 + carrierReachedConfigurationHigh ε 5 n (u t)
          HasDerivAt u (cylinderCompressedField P M 2 n Q a (u t)) t ∧
          (u t).FourierReal ∧ (u t).MetricSymmetric ∧ P.Fits 2 Z ∧ M.Fits 2 Z ∧
          ‖cylinderMassSource M 2 Z‖ ≤ 1/2 ∧
          (∑ b, ∑ k, ‖cylinderUndividedTimeTail P M 2 Z b k‖) ≤ 1/2 ∧
          (∀ k, cylinderCut n (u t k) = u t k) ∧
          (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
            cylinderCutDerivative Q n i (u t (.inl j))) ∧
          E ≤ cap*μ/2 ∧ H ≤ cap*μ^2/2 := by
  obtain ⟨B', _, hB', _, h⟩ :=
    eventually_exists_carrierCutoff_reached_and_priced_of_localized_input_uniform
      c P M hB hT β.rIn_pos β.rIn_lt_rOut
  refine ⟨B', hB', h.mono ?_⟩
  intro S hS Q hSQ hQ d hd
  obtain ⟨N, hN⟩ := hS Q hSQ hQ
  obtain ⟨a₀, E, _, _, hLocal⟩ := hN d hd
  obtain ⟨V,G,a,z₀,v₀,ha,haR,haS,haN,haH,hvH,hz₀,hv₀,hComp,hTrace,hPrices,hFlow⟩ :=
    hLocal p β rfl rfl
  exact ⟨V,G,a,z₀,v₀,ha,haR,haS,haN,haH,hvH,hz₀,hv₀,hComp,⟨a₀,E.localizedTrace hTrace⟩,
    hPrices,eventually_atTop.2 ⟨N,hFlow⟩⟩


theorem eventually_exists_carrierCutoff_reached_of_localized_input (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B T : ℝ} (hB : 0 ≤ B) (hT : 0 < T)
    {p : Space3} (β : ContDiffBump p) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ᶠ S : ℝ in atTop,
    ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∀ d : CarrierData, CarrierInput S Q B d →
    let ε := S ^ (-1/2000 : ℝ)
    let μ := weakScale S
    let cap := S ^ (1/100 : ℝ)
    ∃ (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity)
      (a : ReducedComponent → HarmonicLp 1) (z₀ : ReducedComponent → CylinderL2)
      (v₀ : ReducedRate → CylinderL2),
      (∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V j l) ∧
      (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun q => V j q.1 q.2) ∧
      (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun q => G k q.1 q.2) ∧
      (∀ n (i : Axis) j, cylinderCut n (v₀ (i.succ,j)) =
        cylinderCutDerivative Q n i (cylinderCut n (z₀ j))) ∧
      (∃ a₀ : ℝ → Aux, ∀ t, ∃ y : Amp, ∃ Z : Development, CylinderInitialSlice c (a₀ t) y Z ∧
        (∀ i, position y i = alongCarrier Q t (d.q i) ∧ velocity y i = alongCarrier Q t (d.p i)) ∧
        (∀ j x, x ∈ ball p β.rIn → evalMode Q (V j) t x = (carrierField Z j (-1,x) : ℂ)) ∧
        (∀ (k : ReducedRate) x, x ∈ ball p β.rIn →
          evalMode Q (G k) t x = (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ))) ∧
      ∀ᶠ n : ℕ in atTop, ∃ u : ℝ → CylinderReducedState,
        u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
        ∀ t ∈ Ioo (-T) T,
          let Z := configurationSources 2 n a (u t)
          let E := Real.sqrt (carrierSymmetricEnergySq ε 5 n (cylinderUndividedTimeTail P M 2 Z)
            (fun k => u t (.inr k)))
          let H := B'*μ^2 + carrierReachedConfigurationHigh ε 5 n (u t)
          HasDerivAt u (cylinderCompressedField P M 2 n Q a (u t)) t ∧
          (u t).FourierReal ∧ (u t).MetricSymmetric ∧ P.Fits 2 Z ∧ M.Fits 2 Z ∧
          ‖cylinderMassSource M 2 Z‖ ≤ 1/2 ∧
          (∑ b, ∑ k, ‖cylinderUndividedTimeTail P M 2 Z b k‖) ≤ 1/2 ∧
          (∀ k, cylinderCut n (u t k) = u t k) ∧
          (∀ j (i : Axis), u t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
            cylinderCutDerivative Q n i (u t (.inl j))) ∧
          E ≤ cap*μ/2 ∧ H ≤ cap*μ^2/2 := by
  obtain ⟨B',hB',hPath⟩ := eventually_exists_carrierCutoff_reached_and_priced_of_localized_input c P M hB hT β
  refine ⟨B',hB',hPath.mono ?_⟩
  intro S hS Q hSQ hQ d hd
  obtain ⟨V,G,a,z₀,v₀,ha,_,_,_,_,_,hz₀,hv₀,hGrad,hTrace,_,hFlow⟩ := hS Q hSQ hQ d hd
  exact ⟨V,G,a,z₀,v₀,ha,hz₀,hv₀,hGrad,hTrace,hFlow⟩

end QG.Scalar.Geometry.AuxiliaryPrice
