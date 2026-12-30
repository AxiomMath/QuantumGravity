import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutThirdCap
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierLocalizedUncutPhysicalPrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutConfigurationSpatial
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutAngularRatePrice

/-! Physical prices on the reconstructed localized uncut solution
whose original cutoff family supplies the comparison. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout
open private eLpNorm_weightedCylinder_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence

/-- Pointwise and mean bounds on the actual uncut configuration, rates
and shifted longitudinal derivatives over the closed comparison interval. -/
structure CarrierUncutPhysicalPrices {c : Constants} {P : ReducedTaylorData c}
    {M : ReducedMassTaylor} {Q ρ : ℝ} {a : ReducedComponent → HarmonicLp 1}
    {v₀ : ReducedRate → CylinderL2} (S Gmax CM CZ η : ℝ)
    (U : CarrierUncutEvolution c P M Q ρ a v₀) : Prop where
  configuration : ∀ t ∈ Icc (-ρ) ρ, ∀ θ x,
    ‖fun j => (evalMode Q (sourceDensity 2 (a j + U.increment t j)) θ x).re‖ ≤
      CZ*(S^η*(weakScale S)^2)
  rate : ∀ t ∈ Icc (-ρ) ρ, ∀ k θ x,
    ‖(evalMode 0 (fun l ξ => U.state t (.inr k) (l,ξ)) θ x).re‖ ≤ Gmax*weakScale S
  longitudinal : ∀ t ∈ Icc (-ρ) ρ, ∀ k θ x,
    ‖(evalMode 0 (fun l ξ => U.gradient t 2 (.inr k) (l,ξ)) θ x).re‖ ≤ Gmax*Q*weakScale S
  mean : ∀ t ∈ Icc (-ρ) ρ, ∀ k x,
    |carrierPhaseMean (2*Real.pi)
      (fun θ => (evalMode 0 (fun l ξ => U.state t (.inr k) (l,ξ)) θ x).re)| ≤
        CM*(S^η*(weakScale S)^2)
  angular : ∀ t ∈ Icc (-ρ) ρ, ∀ (k : ReducedRate) θ x, ∃ v : ℝ,
    HasDerivAt (fun φ => (evalMode 0 (fun l ξ => U.state t (.inr k) (l,ξ)) φ x).re) v θ ∧
    ‖v‖ ≤ (Gmax+1)*weakScale S
  configuration_time : ∀ t ∈ Ioo (-ρ) ρ, ∀ j θ x,
    let v := (evalMode Q (fun l ξ => U.state t (.inr (0,j)) (l,ξ)) θ x).re
    HasDerivAt (fun τ => (evalMode Q (sourceDensity 2 (a j + U.increment τ j)) θ x).re) v t ∧
    ‖v‖ ≤ Gmax*weakScale S
  configuration_space : ∀ t ∈ Icc (-ρ) ρ, ∀ j (i : Axis) θ x,
    let v := (evalMode Q (fun l ξ => U.state t (.inr (i.succ,j)) (l,ξ)) θ x).re
    HasLineDerivAt ℝ (fun y => (evalMode Q (sourceDensity 2 (a j + U.increment t j)) θ y).re)
      v x (axis i) ∧ ‖v‖ ≤ Gmax*weakScale S

section Readouts

variable {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
  {Q ρ : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
  {S Gmax CM CZ η : ℝ} {U : CarrierUncutEvolution c P M Q ρ a v₀}
  (h : CarrierUncutPhysicalPrices S Gmax CM CZ η U)
include h

/-- The same pointwise configuration bound holds before carrier phase evaluation. -/
theorem CarrierUncutPhysicalPrices.configuration_envelope {t : ℝ} (ht : t ∈ Icc (-ρ) ρ)
    (θ : ℝ) (x : Space3) :
    ‖fun j => (evalMode 0 (sourceDensity 2 (a j + U.increment t j)) θ x).re‖ ≤
      CZ*(S^η*(weakScale S)^2) := by
  have he : (fun j => (evalMode Q (sourceDensity 2 (a j + U.increment t j)) (θ-Q*x 2) x).re) =
      (fun j => (evalMode 0 (sourceDensity 2 (a j + U.increment t j)) θ x).re) := by
    funext j
    simpa only [zero_mul,add_zero] using congrArg Complex.re
      (evalMode_change_carrier Q 0 θ x (sourceDensity 2 (a j + U.increment t j)))
  rw [← he]
  exact h.configuration t ht _ x

/-- The normalized phase average of the configuration inherits the
same subpolynomial bound by integration over a full period. -/
theorem CarrierUncutPhysicalPrices.configuration_mean {t : ℝ} (ht : t ∈ Icc (-ρ) ρ)
    (j : ReducedComponent) (x : Space3) :
    |carrierPhaseMean (2*Real.pi) (fun θ => (evalMode Q
      (sourceDensity 2 (a j + U.increment t j)) θ x).re)| ≤ CZ*(S^η*(weakScale S)^2) := by
  let C := CZ*(S^η*(weakScale S)^2)
  let f θ := (evalMode Q (sourceDensity 2 (a j + U.increment t j)) θ x).re
  have hPeriod : 0 < 2*Real.pi := by positivity
  have hInt : ‖∫ θ in (0 : ℝ)..2*Real.pi, f θ‖ ≤ C * |2*Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun θ _ =>
      (norm_le_pi_norm (fun j => (evalMode Q (sourceDensity 2 (a j + U.increment t j)) θ x).re) j).trans
        (h.configuration t ht θ x))
  dsimp only [carrierPhaseMean]
  change |(∫ θ in (0 : ℝ)..2*Real.pi, f θ) / (2*Real.pi)| ≤ C
  rw [abs_div, abs_of_pos hPeriod]
  exact (div_le_iff₀ hPeriod).mpr (by simpa only [sub_zero, abs_of_pos hPeriod, Real.norm_eq_abs] using hInt)

/-- A carrier phase translation preserves the rate mean. -/
theorem CarrierUncutPhysicalPrices.mean_at_carrier {t : ℝ} (ht : t ∈ Icc (-ρ) ρ)
    (q : ℝ) (k : ReducedRate) (x : Space3) :
    |carrierPhaseMean (2*Real.pi)
      (fun θ => (evalMode q (fun l ξ => U.state t (.inr k) (l,ξ)) θ x).re)| ≤
        CM*(S^η*(weakScale S)^2) := by
  let f : ModeDensity := fun l ξ => U.state t (.inr k) (l,ξ)
  have hf (l : ℤ) : Measurable (f l) :=
    (Lp.stronglyMeasurable (U.state t (.inr k))).measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨H,hH,hHigh⟩ := U.state_high
  have hWeight : MemLp (cylinderWeightedMode 2 f) 2 phaseFrequencyMeasure :=
    ((eLpNorm_weightedCylinder_mono 2 5 (by decide) (U.state t (.inr k))).trans
      (hHigh t ht (.inr k))).trans_lt hH
  have hF₀ := (developedSource_prices_finite_of_cylinderL2 0 hf hWeight).1
  rw [carrierPhaseMean_evalMode q f x (fun l => (hf l).aestronglyMeasurable) hF₀,
    ← carrierPhaseMean_evalMode 0 f x (fun l => (hf l).aestronglyMeasurable) hF₀]
  exact h.mean t ht k x

end Readouts

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

/-- Ordinary cylindrical Fourier rates on the closed comparison interval. -/
def CarrierUncutRatePrices (ρ : ℝ) (v : ℝ → CylinderReducedState) : Prop :=
  ∀ m : ℕ, ∃ H : ℝ≥0∞, H < ∞ ∧ ∀ t ∈ Icc (-ρ) ρ, ∀ k : ReducedRate,
    eLpNorm (cylinderWeightedMode m (fun l ξ => v t (.inr k) (l,ξ)))
      2 phaseFrequencyMeasure ≤ H

/-- A property supplied on the very cutoff comparison used for the physical prices. -/
def CarrierUncutStateProperty {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (ρ : ℝ) (property : (ℝ → CylinderReducedState) → Prop) : Prop :=
  ∀ {B : ℝ}, 0 ≤ B →
    ∀ᶠ S : ℝ in atTop, ∀ {Q : ℝ}, S ≤ Q → 0 < ρ →
      ∀ {a : ReducedComponent → HarmonicLp 1}
        {v₀ : ReducedRate → CylinderL2} {U : CarrierUncutEvolution c P M Q ρ a v₀}
        {u : ℕ → ℝ → CylinderReducedState}, CarrierUncutComparison S B U u →
      (∀ j, ‖a j‖ ≤ B*weakScale S) →
      (∀ j, carrierRescaledNorm (S ^ (-1/2000 : ℝ)) 5 (sourceDensity 2 (a j)) ≤
        ENNReal.ofReal (B*weakScale S^2)) →
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) →
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
      ∀ {z₀ : ReducedComponent → CylinderL2} {V : ReducedComponent → ModeDensity}
        {G : ReducedRate → ModeDensity},
      CarrierLocalizedEntrancePrices S Q B a z₀ v₀ V G → property U.state

theorem carrierUncutStateProperty_true {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (ρ : ℝ) : CarrierUncutStateProperty P M ρ (fun _ => True) := by
  intro B _
  exact Eventually.of_forall (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

/-- Reconstruct the same localized uncut evolution and retain its
physical prices for every fixed positive loss exponent. -/
theorem eventually_exists_carrierLocalized_uncut_priced_of_stationaryWindow (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B ρ T : ℝ} (hB : 0 ≤ B) (W : CarrierStationaryWindow c B)
    (hρ : 0 < ρ) (hρT : ρ < T) {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut)
    {η : ℝ} (hη : 0 < η)
    (property : (ℝ → CylinderReducedState) → Prop)
    (hProperty : CarrierUncutStateProperty P M ρ property) :
    ∃ Gmax CM CZ A : ℝ, 0 ≤ Gmax ∧ 0 ≤ CM ∧ 0 ≤ CZ ∧ 0 ≤ A ∧
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∃ D ≥ (0 : ℝ), ∀ d : CarrierData, CarrierInput S Q B d →
    ∃ a₀ : ℝ → Aux, ∃ E : CarrierEntranceSlice c Q d a₀,
    auxPrice Q 45 a₀ (A * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S A a₀ ∧
    selectedCarrierEntrance (S := S) (Q := Q) W d = some (a₀, E.development) ∧
    ∀ (p : Space3) (β : ContDiffBump p), β.rIn = rIn → β.rOut = rOut →
    ∃ (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity)
      (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
      (U : CarrierUncutEvolution c P M Q ρ a v₀),
      (∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V j l) ∧
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) ∧
      (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun q => G k q.1 q.2) ∧
      E.AgreesOn V G (ball p β.rIn) ∧
      CarrierUncutPhysicalPrices S Gmax CM CZ η U ∧
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) ∧
      (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
        phaseModeDerivative Q i (sourceDensity 2 (a j)) l) ∧
      (∀ θ : ℝ, ∀ p : Four, p.1 ∈ Ioo (-ρ) ρ →
        ∀ (j : ReducedComponent) (L : List Index), L ≠ [] → (L.length ≤ 2 ∨ L.length = 3 ∧ L.count 0 ≤ 1) →
          ‖exteriorD4Word L (carrierField (U.development θ) j) p‖ ≤ D) ∧
      property U.state ∧
      ∃ (B₀ : ℝ) (u : ℕ → ℝ → CylinderReducedState), CarrierUncutComparison S B₀ U u := by
  obtain ⟨B₀,A,hB₀,hA,hComparison⟩ := eventually_exists_carrierLocalized_uncut_comparison_of_stationaryWindow c P M hB W hρ hρT hIn hOut
  obtain ⟨Gmax,CM,CZ,hGmax,hCM,hCZ,hPrices⟩ :=
    exists_eventually_uncut_physical_prices_of_reached_uniform P M hρ hB₀
      (C₀ := ENNReal.ofReal B₀) (C₁ := ENNReal.ofReal B₀) ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top hη
  refine ⟨Gmax,CM,CZ,A,hGmax,hCM,hCZ,hA,?_⟩
  filter_upwards [hComparison,hPrices,eventually_carrierUncut_angularRate_price_of_comparison,
    hProperty hB₀]
    with S hComparison hPrices hAngular hPropertyS
  intro Q hSQ hQmax
  obtain ⟨H,V,hH,hV,hData⟩ := hComparison Q hSQ hQmax
  obtain ⟨D,hD,hJet⟩ := exists_carrierDevelopment_firstSecond_cap Q ρ hH hV
  obtain ⟨D₃,hD₃,hJet₃⟩ := exists_carrierDevelopment_thirdCauchy_cap Q ρ hH
  refine ⟨max D D₃,hD.trans (le_max_left ..),?_⟩
  intro d hd
  obtain ⟨a₀,E,hAux,hGraph,hSelected,hLocal⟩ := hData d hd
  refine ⟨a₀,E,hAux,hGraph,hSelected,?_⟩
  intro p β hβIn hβOut
  obtain ⟨V,G,a,v₀,U,ha,haR,hv₀,hTrace,z₀,u,hz₀,hEntry,haN,haH,_,hu,hHigh,hTime,haS⟩ :=
    hLocal p β hβIn hβOut
  obtain ⟨g,hg,hPrice⟩ := hPrices Q hSQ hQmax a z₀ v₀ V G u U.state haR hEntry.configuration
    hz₀ hv₀ haN haH hEntry.original hEntry.slow hEntry.rate hEntry.gradient hEntry.gradient_high
    (fun n j i => hEntry.cutoff_gradient n i j) hu.reached hu.state_limit
  have hLong t (ht : t ∈ Icc (-ρ) ρ) k θ x :
      ‖(evalMode 0 (fun l ξ => U.gradient t 2 (.inr k) (l,ξ)) θ x).re‖ ≤ Gmax*Q*weakScale S := by
    have hEq : U.gradient t 2 (.inr k) = g t k :=
      Lp.ext ((U.gradient_density t ht 2 (.inr k)).trans (hg t ht k).symm)
    rw [hEq]
    exact ((hPrice t ht).2.1 k θ x).2
  have hRate (t : ℝ) (ht : t ∈ Icc (-ρ) ρ) (k : ReducedRate) (θ : ℝ) (x : Space3) :
      ‖(evalMode Q (fun l ξ => U.state t (.inr k) (l,ξ)) θ x).re‖ ≤ Gmax*weakScale S := by
    have he := evalMode_change_carrier 0 Q θ x (fun l ξ => U.state t (.inr k) (l,ξ))
    rw [← he, zero_mul, sub_zero]
    exact ((hPrice t ht).2.1 k (θ+Q*x 2) x).1
  refine ⟨V,G,a,v₀,U,ha,haR,hv₀,hTrace,
    ⟨?_,?_,hLong,?_,hAngular Q hSQ hu hGmax hLong,?_,?_⟩,haS,hEntry.gradient,?_,
      hPropertyS hSQ hρ hu haN haH haR haS hEntry,B₀,u,hu⟩
  · intro t ht θ x
    have hConfig : (fun j => (evalMode Q (sourceDensity 2 (a j + U.increment t j)) θ x).re) =
        uncutConfigurationReadout 2 Q θ x a (U.state t) := by
      funext j
      rw [U.configuration_readout ht j θ x, Complex.add_re]
      rfl
    rw [hConfig]
    exact (hPrice t ht).1 θ x
  · exact fun t ht k θ x => ((hPrice t ht).2.1 k θ x).1
  · exact fun t ht => (hPrice t ht).2.2
  · exact fun t ht j θ x => ⟨U.hasDerivAt_configuration_readout ht j θ x,
      hRate t (Ioo_subset_Icc_self ht) (0,j) θ x⟩
  · exact fun t ht j i θ x => ⟨U.hasLineDerivAt_configuration_readout ht j i θ x (hEntry.gradient i j),
      hRate t ht (i.succ,j) θ x⟩
  · intro θ p hp j L hL hOrder
    rcases hOrder with h₂ | ⟨h₃,hTimeCount⟩
    · exact (hJet hu hEntry.gradient hHigh hTime θ p hp j L hL h₂).trans (le_max_left ..)
    · exact (hJet₃ hu haR hEntry.gradient hHigh θ p hp j L h₃ hTimeCount).trans (le_max_right ..)

theorem eventually_exists_carrierLocalized_uncut_priced_uniform_with_state_property (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B ρ T : ℝ} (hB : 0 ≤ B)
    (hρ : 0 < ρ) (hρT : ρ < T) {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut)
    {η : ℝ} (hη : 0 < η)
    (property : (ℝ → CylinderReducedState) → Prop)
    (hProperty : CarrierUncutStateProperty P M ρ property) :
    ∃ Gmax CM CZ A : ℝ, 0 ≤ Gmax ∧ 0 ≤ CM ∧ 0 ≤ CZ ∧ 0 ≤ A ∧
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∃ D ≥ (0 : ℝ), ∀ d : CarrierData, CarrierInput S Q B d →
    ∃ a₀ : ℝ → Aux, ∃ E : CarrierEntranceSlice c Q d a₀,
    auxPrice Q 45 a₀ (A * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S A a₀ ∧
    ∀ (p : Space3) (β : ContDiffBump p), β.rIn = rIn → β.rOut = rOut →
    ∃ (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity)
      (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
      (U : CarrierUncutEvolution c P M Q ρ a v₀),
      (∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V j l) ∧
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) ∧
      (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun q => G k q.1 q.2) ∧
      E.AgreesOn V G (ball p β.rIn) ∧
      CarrierUncutPhysicalPrices S Gmax CM CZ η U ∧
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) ∧
      (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
        phaseModeDerivative Q i (sourceDensity 2 (a j)) l) ∧
      (∀ θ : ℝ, ∀ p : Four, p.1 ∈ Ioo (-ρ) ρ →
        ∀ (j : ReducedComponent) (L : List Index), L ≠ [] → (L.length ≤ 2 ∨ L.length = 3 ∧ L.count 0 ≤ 1) →
          ‖exteriorD4Word L (carrierField (U.development θ) j) p‖ ≤ D) ∧
      property U.state ∧
      ∃ (B₀ : ℝ) (u : ℕ → ℝ → CylinderReducedState), CarrierUncutComparison S B₀ U u := by
  obtain ⟨Gmax, CM, CZ, A, hGmax, hCM, hCZ, hA, hSelect⟩ :=
    eventually_exists_carrierLocalized_uncut_priced_of_stationaryWindow c P M hB (carrierStationaryWindow c B hB)
      hρ hρT hIn hOut hη property hProperty
  refine ⟨Gmax, CM, CZ, A, hGmax, hCM, hCZ, hA, hSelect.mono ?_⟩
  intro S hS Q hSQ hQ
  obtain ⟨D, hD, hData⟩ := hS Q hSQ hQ
  refine ⟨D, hD, ?_⟩
  intro d hd
  obtain ⟨a₀, E, hAux, hGraph, _, hLocal⟩ := hData d hd
  exact ⟨a₀, E, hAux, hGraph, hLocal⟩

theorem eventually_exists_carrierLocalized_uncut_priced_uniform (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B ρ T : ℝ} (hB : 0 ≤ B)
    (hρ : 0 < ρ) (hρT : ρ < T) {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut)
    {η : ℝ} (hη : 0 < η) :
    ∃ Gmax CM CZ A : ℝ, 0 ≤ Gmax ∧ 0 ≤ CM ∧ 0 ≤ CZ ∧ 0 ≤ A ∧
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∃ D ≥ (0 : ℝ), ∀ d : CarrierData, CarrierInput S Q B d →
    ∃ a₀ : ℝ → Aux, ∃ E : CarrierEntranceSlice c Q d a₀,
    auxPrice Q 45 a₀ (A * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S A a₀ ∧
    ∀ (p : Space3) (β : ContDiffBump p), β.rIn = rIn → β.rOut = rOut →
    ∃ (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity)
      (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
      (U : CarrierUncutEvolution c P M Q ρ a v₀),
      (∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V j l) ∧
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) ∧
      (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun q => G k q.1 q.2) ∧
      E.AgreesOn V G (ball p β.rIn) ∧
      CarrierUncutPhysicalPrices S Gmax CM CZ η U ∧
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) ∧
      (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
        phaseModeDerivative Q i (sourceDensity 2 (a j)) l) ∧
      (∀ θ : ℝ, ∀ p : Four, p.1 ∈ Ioo (-ρ) ρ →
        ∀ (j : ReducedComponent) (L : List Index), L ≠ [] → (L.length ≤ 2 ∨ L.length = 3 ∧ L.count 0 ≤ 1) →
          ‖exteriorD4Word L (carrierField (U.development θ) j) p‖ ≤ D) ∧
      ∃ (B₀ : ℝ) (u : ℕ → ℝ → CylinderReducedState), CarrierUncutComparison S B₀ U u := by
  obtain ⟨Gmax,CM,CZ,A,hGmax,hCM,hCZ,hA,hSelect⟩ :=
    eventually_exists_carrierLocalized_uncut_priced_uniform_with_state_property c P M hB hρ hρT
      hIn hOut hη (fun _ => True) (carrierUncutStateProperty_true P M ρ)
  refine ⟨Gmax,CM,CZ,A,hGmax,hCM,hCZ,hA,hSelect.mono ?_⟩
  intro S hS Q hSQ hQ
  obtain ⟨D,hD,hData⟩ := hS Q hSQ hQ
  refine ⟨D,hD,?_⟩
  intro d hd
  obtain ⟨a₀,E,hAux,hGraph,hLocal⟩ := hData d hd
  refine ⟨a₀,E,hAux,hGraph,?_⟩
  intro p β hIn hOut
  obtain ⟨V,G,a,v₀,U,ha,haR,hv₀,hTrace,hPrices,haS,hGrad,hJet,_,hCompare⟩ :=
    hLocal p β hIn hOut
  exact ⟨V,G,a,v₀,U,ha,haR,hv₀,hTrace,hPrices,haS,hGrad,hJet,hCompare⟩

/-- Fixed-buffer form of the common-entrance priced uncut comparison. -/
theorem eventually_exists_carrierLocalized_uncut_priced (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B ρ T : ℝ} (hB : 0 ≤ B)
    (hρ : 0 < ρ) (hρT : ρ < T) {p : Space3} (β : ContDiffBump p)
    {η : ℝ} (hη : 0 < η) :
    ∃ Gmax CM CZ : ℝ, 0 ≤ Gmax ∧ 0 ≤ CM ∧ 0 ≤ CZ ∧
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∀ d : CarrierData, CarrierInput S Q B d →
    ∃ (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity)
      (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
      (U : CarrierUncutEvolution c P M Q ρ a v₀),
      (∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V j l) ∧
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) ∧
      (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun q => G k q.1 q.2) ∧
      (∃ a₀ : ℝ → Aux, ∀ t, ∃ y : Amp, ∃ Z : Development, CylinderInitialSlice c (a₀ t) y Z ∧
        (∀ i, position y i = alongCarrier Q t (d.q i) ∧ velocity y i = alongCarrier Q t (d.p i)) ∧
        (∀ j x, x ∈ ball p β.rIn → evalMode Q (V j) t x = (carrierField Z j (-1,x) : ℂ)) ∧
        (∀ (k : ReducedRate) x, x ∈ ball p β.rIn →
          evalMode Q (G k) t x = (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ))) ∧
      CarrierUncutPhysicalPrices S Gmax CM CZ η U ∧
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) ∧
      (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
        phaseModeDerivative Q i (sourceDensity 2 (a j)) l) ∧
      ∃ (B₀ : ℝ) (u : ℕ → ℝ → CylinderReducedState), CarrierUncutComparison S B₀ U u := by
  obtain ⟨Gmax,CM,CZ,_,hGmax,hCM,hCZ,_,h⟩ := eventually_exists_carrierLocalized_uncut_priced_uniform c P M hB hρ hρT
    β.rIn_pos β.rIn_lt_rOut hη
  refine ⟨Gmax,CM,CZ,hGmax,hCM,hCZ,h.mono ?_⟩
  intro S hS Q hSQ hQmax d hd
  obtain ⟨_,_,hData⟩ := hS Q hSQ hQmax
  obtain ⟨a₀,E,_,_,hLocal⟩ := hData d hd
  obtain ⟨V,G,a,v₀,U,ha,haR,hv₀,hTrace,hPrices,haS,hGrad,_,B₀,u,hu⟩ := hLocal p β rfl rfl
  exact ⟨V,G,a,v₀,U,ha,haR,hv₀,⟨a₀,E.localizedTrace hTrace⟩,hPrices,haS,hGrad,B₀,u,hu⟩

end QG.Scalar.Geometry.AuxiliaryPrice
