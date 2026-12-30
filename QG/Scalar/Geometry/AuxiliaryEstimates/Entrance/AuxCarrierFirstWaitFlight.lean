import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstWaitConserved
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierFlight

/-! The canonical first flight with the original cutoff limits and entrance. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge ADM

open private tendsto_weakScale_power from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass
open private waveGauge_physicalDates from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalDates
open private reduced_carrierAtPhysicalDates from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstWaitConserved
open private CarrierUncutEvolution.field_development from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierWholeSpacePrices
open private carrierFour_norm_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstWaitCharge

/-- The actual glued first wait carries its quadratic ADM four-vector.
Arbitrary-order ordinary rate integrability on the same translated
cutoff limits gives the full canonical flight. The original Newton
graph supplies the sharp entrance derivatives, and ordinary order ten
with the reduced equation gives a uniform cap through order three. -/
theorem eventually_exists_carrierFirstWait_flight_of_stationaryWindow_with_state_property
    (c : Constants) (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    {B η δ : ℝ} (hB : 0 ≤ B) (W : CarrierStationaryWindow c B) (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1)
    (property : (ℝ → CylinderReducedState) → Prop)
    (hProperty : CarrierUncutStateProperty P M 7 property) :
    ∃ Gmax CM CZ B' K : ℝ, 0 ≤ B' ∧ 0 ≤ K ∧ ∀ᶠ S : ℝ in atTop,
      ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a : ℝ → Aux) (E : CarrierEntranceSlice c Q d a) (F : ℝ → Development)
        (A : ∀ o : Space3, CarrierLocalizedUncutPatch E P M 7 S Gmax CM CZ η (5 * (1 + 7) + 1) o),
        let Z (θ : ℝ) := carrierAtPhysicalDates (F θ)
        QG.Canonical.solvesCarrier c Q d a Z ∧ auxPrice Q 12 a (B' * weakScale S ^ 2) ∧
        CarrierEntranceGraph Q S B' a ∧ S ^ (-1 + δ) < 1 ∧
        selectedCarrierEntrance (S := S) (Q := Q) W d = some (a, E.development) ∧
        CarrierWholeSpaceSlab c 7 E.development F ∧
        (∀ o θ p, p ∈ carrierConeRegion 7 (5 * (1 + 7) + 1) o →
          (F θ).1 =ᶠ[𝓝 p] ((A o).evolution.development θ).1 ∧
          (F θ).2 =ᶠ[𝓝 p] ((A o).evolution.development θ).2) ∧
        (∀ o, property (A o).evolution.state) ∧
        ∀ θ, Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S ^ (-1 + δ)) ∧
          ∃ p : Four, ‖p‖ ≤ K * weakScale S ^ 2 ∧ Lab.EndCharge c (Z θ) (-1) p ∧
            ((∀ (o : Space3) (s : ℕ), ∃ H : ℝ≥0∞, H < ⊤ ∧
              ∀ t ∈ Icc (-7 : ℝ) 7, ∀ k : ReducedRate,
                eLpNorm (cylinderWeightedMode s (fun l ξ => (A o).evolution.state t (.inr k) (l,ξ)))
                  2 phaseFrequencyMeasure ≤ H) →
              Lab.Flight c (Z θ) (Icc (-2) 5) p) := by
  obtain ⟨ε,hε,hFlight⟩ := exists_carrierFlight_of_sharp_cauchy c (-2) 5
  obtain ⟨Gmax,CM,CZ,B',hB',hWait⟩ := eventually_exists_carrierWholeSpaceGlobalSlab_of_stationaryWindow c P M hB W
    (ρ := 7) (T := 8) (by norm_num) (by norm_num) hη hηδ hδ property hProperty
  obtain ⟨K,hK,hCharge⟩ := eventually_CarrierEntranceSlice_ADM_charges_of_graph c hB hB'
  have hDecay : Tendsto (fun S : ℝ => CZ * (S ^ η * (weakScale S)^2)) atTop (𝓝 0) := by
    have hBase := tendsto_weakScale_power (b := η / 2) (by linarith)
    have hSq := (hBase.pow 2).const_mul CZ
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hSq
    apply hSq.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
    rw [mul_pow, ← Real.rpow_mul_natCast hS.le]
    norm_num
  refine ⟨Gmax,CM,CZ,B',2*K,hB',by positivity,?_⟩
  filter_upwards [hWait,hCharge,hDecay.eventually_lt_const hε,eventually_gt_atTop (1 : ℝ)] with
    S hWait hCharge hSmall hS
  intro Q hSQ hQ d hd
  obtain ⟨a,E,F,A,hAux,hGraph,hSelected,hF,hGerm,hState,⟨D,hD,hJet⟩,hSlab⟩ := hWait Q hSQ hQ d hd
  let Z (θ : ℝ) := carrierAtPhysicalDates (F θ)
  let I := Ioo (-8 : ℝ) 6
  let O := I ×ˢ (univ : Set Space3)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hClosed : Icc (-2 : ℝ) 5 ⊆ I := by intro t ht; exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hTimeShift (t : ℝ) (ht : t ∈ I) : t+1 ∈ Ioo (-7 : ℝ) 7 :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hShift {p : Four} (hp : p ∈ O) : p+(1,0) ∈ carrierSignedSlab 7 :=
    ⟨hTimeShift p.1 hp.1,mem_univ _⟩
  refine ⟨a,E,F,A,
    fun θ => ⟨E.amplitude θ,(E.slice θ).smooth,E.data θ,E.stationary θ,
      hF.physicalDates_developsFrom (by norm_num) θ⟩,
    hAux,hGraph,Real.rpow_lt_one_of_one_lt_of_neg hS (by linarith),hSelected,hF,hGerm,hState,?_⟩
  intro θ
  have hEntrance (x : Space3) := hF.physicalDates_entrance θ x
  let mass := ∫ x, Energy.bulk c (Energy.data (E.amplitude θ)) (Energy.potentials (a θ)) x
  let momentum := fun i => -(∫ x, entranceTranslationDensity c (E.amplitude θ) (a θ) i x)
  obtain ⟨hMass,hMomentum,hSize,hMomSize⟩ := hCharge hd E hGraph θ
  let p : Four := (mass,WithLp.toLp 2 momentum)
  have hInitial : Lab.EndCharge c (Z θ) (-1) p :=
    (hF.physicalDates_endCharge (by norm_num) θ p).mpr ⟨hMass,hMomentum⟩
  refine ⟨globalSlab_carrierAtPhysicalDates (hSlab θ) (by norm_num),p,?_,hInitial,?_⟩
  · simpa only [mul_assoc] using carrierFour_norm_le (mul_nonneg hK (sq_nonneg (weakScale S))) hSize hMomSize
  intro hPrice
  have hSmooth := hF.physicalDates_smoothSlab_of_rate_prices A hGerm hPrice θ hTimeShift
  have hg (n : ℕ) (i j : Index) : ContDiffOn ℝ (n : ℕ∞ω) (fun q => (Z θ).1 q i j) O :=
    fun q hq => (hSmooth.metric q hq.1 i j n).contDiffWithinAt
  have hφ (n : ℕ) : ContDiffOn ℝ (n : ℕ∞ω) (Z θ).2 O :=
    fun q hq => (hSmooth.scalar q hq.1 n).contDiffWithinAt
  have hSym (q : Four) (hq : q.1 ∈ I) := (hSmooth.signature q hq).1
  have hGauge (q : Four) (hq : q.1 ∈ I) :=
    (waveGauge_physicalDates (F θ) q).mpr (hF.harmonic θ _ (hShift ⟨hq,mem_univ _⟩))
  have hEq (q : Four) (hq : q.1 ∈ I) :=
    (reduced_carrierAtPhysicalDates c (F θ) q).mpr (hF.reduced θ _ (hShift ⟨hq,mem_univ _⟩))
  have hNear (q : Four) (hq : q.1 ∈ I) : ‖fun j => carrierField (Z θ) j q‖ < ε := by
    let q' := q + ((1,0) : Four)
    have hq' := hShift (show q ∈ O from ⟨hq,mem_univ _⟩)
    obtain ⟨hg,hφ⟩ := hGerm q'.2 θ q' (carrierConeRegion_own_centre hq')
    have he : (fun j => carrierField (Z θ) j q) =
        fun j => (A q'.2).evolution.configurationField θ j q' := by
      funext j
      rw [← CarrierUncutEvolution.field_development (A q'.2).evolution θ j]
      cases j with
      | inl ij => exact congrArg (fun g : Tensor => g ij.1 ij.2 - flat4 ij.1 ij.2) hg.eq_of_nhds
      | inr u => exact hφ.eq_of_nhds
    rw [he]
    exact ((A q'.2).prices.configuration q'.1 (Ioo_subset_Icc_self hq'.1) θ q'.2).trans_lt hSmall
  have hSmoothClosed : SmoothSlab c (Z θ) (Icc (-2) 5) :=
    ⟨fun q hq => hSmooth.metric q (hClosed hq),fun q hq => hSmooth.scalar q (hClosed hq),
      fun q hq => hSmooth.signature q (hClosed hq),fun q hq => hSmooth.equations q (hClosed hq)⟩
  apply hFlight isOpen_Ioo hClosed hg hφ hSym hGauge hEq hNear hSmoothClosed hD
    (τ := -1) (by norm_num) _ _ hInitial
  · intro t ht x j L hL hLen
    have he : carrierField (Z θ) j = fun q => carrierField (F θ) j (((1,0) : Four) + (1 : ℝ) • q) := by
      funext q
      cases j <;> simp [Z,carrierField,carrierAtPhysicalDates,add_comm]
    rw [he,exteriorD4Word_affine _ one_ne_zero,one_pow,one_mul,add_comm,one_smul]
    exact hJet θ _ (hShift ⟨hClosed ht,mem_univ _⟩) j L hL hLen
  · intro n
    obtain ⟨z,hz,_,rfl⟩ := hGraph
    obtain ⟨C,hC,hCauchy⟩ := E.sharp_physical_spatial_words_of_graph hd hz θ n
    refine ⟨C,hC,?_⟩
    intro x j L hLen hCount
    have hFreg : ContDiffOn ℝ (L.length : ℕ∞ω) (carrierField (Z θ) j) O := by
      cases j with
      | inl ij => exact (hg L.length ij.1 ij.2).sub contDiffOn_const
      | inr u => exact hφ L.length
    apply CarrierCauchyJetEq.endWord_bound_of_spatial_profiles hO
      (fun y => ⟨hClosed (by norm_num),mem_univ y⟩) hEntrance hFreg hCount _ _ x
    · intro y W hW
      simpa only [hW] using (hCauchy y j W (by omega)).1
    · intro y W hW
      have he : W.length + 2 = L.length + 1 := by omega
      simpa only [he] using (hCauchy y j W (by omega)).2

theorem eventually_exists_carrierFirstWait_flight_of_prices_with_state_property
    (c : Constants) (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    {B η δ : ℝ} (hB : 0 ≤ B) (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1)
    (property : (ℝ → CylinderReducedState) → Prop)
    (hProperty : CarrierUncutStateProperty P M 7 property) :
    ∃ Gmax CM CZ B' K : ℝ, 0 ≤ B' ∧ 0 ≤ K ∧ ∀ᶠ S : ℝ in atTop,
      ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a : ℝ → Aux) (E : CarrierEntranceSlice c Q d a) (F : ℝ → Development)
        (A : ∀ o : Space3, CarrierLocalizedUncutPatch E P M 7 S Gmax CM CZ η (5 * (1 + 7) + 1) o),
        let Z (θ : ℝ) := carrierAtPhysicalDates (F θ)
        QG.Canonical.solvesCarrier c Q d a Z ∧ auxPrice Q 12 a (B' * weakScale S ^ 2) ∧
        CarrierEntranceGraph Q S B' a ∧ S ^ (-1 + δ) < 1 ∧
        (∀ o, property (A o).evolution.state) ∧
        ∀ θ, Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S ^ (-1 + δ)) ∧
          ∃ p : Four, ‖p‖ ≤ K * weakScale S ^ 2 ∧ Lab.EndCharge c (Z θ) (-1) p ∧
            ((∀ (o : Space3) (s : ℕ), ∃ H : ℝ≥0∞, H < ⊤ ∧
              ∀ t ∈ Icc (-7 : ℝ) 7, ∀ k : ReducedRate,
                eLpNorm (cylinderWeightedMode s (fun l ξ => (A o).evolution.state t (.inr k) (l,ξ)))
                  2 phaseFrequencyMeasure ≤ H) →
              Lab.Flight c (Z θ) (Icc (-2) 5) p) := by
  obtain ⟨Gmax, CM, CZ, B', K, hB', hK, hSelect⟩ :=
    eventually_exists_carrierFirstWait_flight_of_stationaryWindow_with_state_property c P M hB (carrierStationaryWindow c B hB)
      hη hηδ hδ property hProperty
  refine ⟨Gmax, CM, CZ, B', K, hB', hK, hSelect.mono ?_⟩
  intro S hS Q hSQ hQ d hd
  obtain ⟨a, E, F, A, hSolve, hAux, hGraph, he, _, _, _, hState, hPhase⟩ := hS Q hSQ hQ d hd
  exact ⟨a, E, F, A, hSolve, hAux, hGraph, he, hState, hPhase⟩

theorem eventually_exists_carrierFirstWait_flight_of_prices
    (c : Constants) (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    {B η δ : ℝ} (hB : 0 ≤ B) (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1) :
    ∃ Gmax CM CZ B' K : ℝ, 0 ≤ B' ∧ 0 ≤ K ∧ ∀ᶠ S : ℝ in atTop,
      ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a : ℝ → Aux) (E : CarrierEntranceSlice c Q d a) (F : ℝ → Development)
        (A : ∀ o : Space3, CarrierLocalizedUncutPatch E P M 7 S Gmax CM CZ η (5 * (1 + 7) + 1) o),
        let Z (θ : ℝ) := carrierAtPhysicalDates (F θ)
        QG.Canonical.solvesCarrier c Q d a Z ∧ auxPrice Q 12 a (B' * weakScale S ^ 2) ∧
        CarrierEntranceGraph Q S B' a ∧ S ^ (-1 + δ) < 1 ∧
        ∀ θ, Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S ^ (-1 + δ)) ∧
          ∃ p : Four, ‖p‖ ≤ K * weakScale S ^ 2 ∧ Lab.EndCharge c (Z θ) (-1) p ∧
            ((∀ (o : Space3) (s : ℕ), ∃ H : ℝ≥0∞, H < ⊤ ∧
              ∀ t ∈ Icc (-7 : ℝ) 7, ∀ k : ReducedRate,
                eLpNorm (cylinderWeightedMode s (fun l ξ => (A o).evolution.state t (.inr k) (l,ξ)))
                  2 phaseFrequencyMeasure ≤ H) →
              Lab.Flight c (Z θ) (Icc (-2) 5) p) := by
  obtain ⟨Gmax,CM,CZ,B',K,hB',hK,hSelect⟩ :=
    eventually_exists_carrierFirstWait_flight_of_prices_with_state_property c P M hB hη hηδ hδ
      (fun _ => True) (carrierUncutStateProperty_true P M 7)
  refine ⟨Gmax,CM,CZ,B',K,hB',hK,hSelect.mono ?_⟩
  intro S hS Q hSQ hQ d hd
  obtain ⟨a,E,F,A,hSolve,hAux,hGraph,he,_,hPhase⟩ := hS Q hSQ hQ d hd
  exact ⟨a,E,F,A,hSolve,hAux,hGraph,he,hPhase⟩

/-- All-order rates on the selected comparisons supply a flight on the original glued slab. -/
theorem eventually_exists_carrierFirstWait_flight_of_rate_supplier
    (c : Constants) (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    {B η δ : ℝ} (hB : 0 ≤ B) (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1)
    (hRates : CarrierUncutStateProperty P M 7 (CarrierUncutRatePrices 7)) :
    ∃ Gmax CM CZ B' K : ℝ, 0 ≤ B' ∧ 0 ≤ K ∧ ∀ᶠ S : ℝ in atTop,
      ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a : ℝ → Aux) (E : CarrierEntranceSlice c Q d a) (F : ℝ → Development)
        (A : ∀ o : Space3, CarrierLocalizedUncutPatch E P M 7 S Gmax CM CZ η (5 * (1 + 7) + 1) o),
        let Z (θ : ℝ) := carrierAtPhysicalDates (F θ)
        QG.Canonical.solvesCarrier c Q d a Z ∧ auxPrice Q 12 a (B' * weakScale S ^ 2) ∧
        CarrierEntranceGraph Q S B' a ∧ S ^ (-1 + δ) < 1 ∧
        (∀ o, CarrierUncutRatePrices 7 (A o).evolution.state) ∧
        ∀ θ, Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S ^ (-1 + δ)) ∧
          ∃ p : Four, ‖p‖ ≤ K * weakScale S ^ 2 ∧ Lab.EndCharge c (Z θ) (-1) p ∧
            Lab.Flight c (Z θ) (Icc (-2) 5) p := by
  obtain ⟨Gmax,CM,CZ,B',K,hB',hK,hSelect⟩ :=
    eventually_exists_carrierFirstWait_flight_of_prices_with_state_property c P M hB hη hηδ hδ
      (CarrierUncutRatePrices 7) hRates
  refine ⟨Gmax,CM,CZ,B',K,hB',hK,hSelect.mono ?_⟩
  intro S hS Q hSQ hQ d hd
  obtain ⟨a,E,F,A,hSolve,hAux,hGraph,he,hRate,hPhase⟩ := hS Q hSQ hQ d hd
  exact ⟨a,E,F,A,hSolve,hAux,hGraph,he,hRate,fun θ => by
    obtain ⟨hSlab,p,hSize,hCharge,hFlight⟩ := hPhase θ
    exact ⟨hSlab,p,hSize,hCharge,hFlight hRate⟩⟩

end QG.Scalar.Geometry.AuxiliaryPrice
