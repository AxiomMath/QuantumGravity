import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedChargedSourceWeights
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedSelectedMoments
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalEstimates
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedPostflightWholeSpace
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedOrdinaryEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalMoments
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFlightAllOrders
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedAuxiliarySmooth

/-! The charged stationary-selected carrier and its actual signed second development. -/

noncomputable section
open Filter Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private CarrierUncutEvolution.field_development from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierWholeSpacePrices

set_option maxRecDepth 6500 in
set_option maxHeartbeats 9000000 in
/-- The stationary-selected first flight has one actual harmonic second
development for every allowed changed offer. The closed physical wait
from the offer to five lies strictly inside the comparison. The
second entrance carries the actual cubic ADM energy difference and the common weak slab estimates. -/
theorem eventually_exists_carrierFirstFlight_chargedSecondSlab_selected (c : Constants)
    {B η δ α ξ κ ε : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1)
    (hα : 0 < α) (hαsmall : α < 1/4000) (hξ : ξ ≤ α)
    (hακ : 3*α < κ) (hκ : κ < 1/2) (hκδ : κ ≤ δ) (hε : 0 < ε) :
    ∃ B' K₀ K₁ : ℝ, ∃ J V W : ℝ≥0∞, 0 ≤ B' ∧ 0 ≤ K₀ ∧ 0 ≤ K₁ ∧ J < (∞ : ℝ≥0∞) ∧
      ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S*Real.log S^(1/20 : ℝ) →
      ∃ Djet ≥ (0 : ℝ), ∀ d : CarrierData, CarrierInput S Q B d →
        ∃ (a : ℝ → Aux) (Z : ℝ → Development),
          QG.Canonical.solvesCarrier c Q d a Z ∧ auxPrice Q 12 a (B'*weakScale S^2) ∧
          CarrierEntranceGraph Q S B' a ∧ S^(-1+δ) < 1 ∧
          (∀ θ, Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S^(-1+δ)) ∧
            ∃ p : Four, ‖p‖ ≤ K₀*weakScale S^2 ∧ Lab.Flight c (Z θ) (Icc (-2) 5) p) ∧
          (∃ E₀ G : ℝ → Development, Z = (fun θ => carrierCanonicalDevelopment (G θ)) ∧
            selectedCarrierEntrance (S := S) (Q := Q) (carrierStationaryWindow c B hB) d = some (a,E₀) ∧
            CarrierWholeSpaceSlab c 7 E₀ G) ∧
          ∀ t ∈ Icc (-2 : ℝ) 5, ∀ v, RestartInput S ξ v →
            ∃ (R : CarrierOfferFourierReopening c S Q α κ J v Z t)
              (E : CarrierReopenedFourierEntrance c Q t (-1) v Z R.auxiliary
                (V * reopenedFourierValueBudget c J W S α ξ κ)
                (V * reopenedFourierRateBudget c J S α ξ κ))
              (F : ℝ → Development),
              CarrierWholeSpaceSlab c 8 E.extension F ∧
              (∀ θ p, p ∈ carrierSignedSlab 8 → ‖fun j => carrierField (F θ) j p‖ < ε) ∧
              (∀ θ p, p ∈ carrierSignedSlab 8 →
                ∀ (j : ReducedComponent) (w : List Index), w ≠ [] → w.length ≤ 3 →
                  ‖exteriorD4Word w (carrierField (F θ) j) p‖ ≤ Djet) ∧
              (∀ θ, Reopened c v (Z θ) (carrierReopenedAtDate t (F θ)) t (R.auxiliary θ) ∧
                Lab.GlobalSlab c (carrierReopenedAtDate t (F θ)) (Icc t 5) S B' (S^(-1+δ)) ∧
                ∀ p : Four, Lab.Flight c (Z θ) (Icc (-2) 5) p →
                  ‖p‖ ≤ K₀*weakScale S^2 →
                  ∃ q : Four, Lab.EndCharge c (carrierReopenedAtDate t (F θ)) t q ∧
                    ‖q‖ ≤ (K₀+K₁)*weakScale S^2 ∧
                    |q.1-p.1| ≤ K₁*weakScale S^3*S^δ ∧
                    ‖q-p‖ ≤ K₁*weakScale S^3*S^(3*α : ℝ) ∧
                    Lab.Flight c (carrierReopenedAtDate t (F θ)) (Icc t 5) q) ∧
              QG.Canonical.CarrierEstimates c S Q (max (max (B+1) B') (max (K₀+K₁) K₁)) δ t
                d v Z (fun θ => carrierReopenedAtDate t (F θ)) := by
  obtain ⟨εFlight,hεFlight,hConserve⟩ := exists_carrierReopened_flight_of_smooth_glued c 0 7
  obtain ⟨P⟩ := exists_reducedTaylorData c
  obtain ⟨M⟩ := exists_reducedMassTaylor
  have hαδ : 3*α ≤ δ := hακ.le.trans hκδ
  obtain ⟨B',K₀,K₁,C,L,J,Jφ,K,Jφ',hB',hK₀,hK₁,hC,hL,hJ,hJφ,hK,hJφ',hFlight⟩ :=
    eventually_exists_carrierFirstFlight_chargedReopening_with_sharpPhaseRates_and_mean_and_source_weights_and_priced_scalar
      c hB hη hηδ hδ hα hξ hακ hκ hαδ
  obtain ⟨D,hD,hOrd⟩ :=
    exists_eventually_reopenedFourier_ordinary_entrance_bounds c hK hJ hJφ hα.le hξ hκ
  let ζ := (α+δ)/2
  have hαζ : α < ζ := by dsimp [ζ]; linarith
  have hζδ : ζ < δ := by dsimp [ζ]; linarith
  obtain ⟨_,_,CZ,B₂,_,_,_,_,hWhole⟩ :=
    eventually_exists_reopenedWholeSpaceGlobalSlab_with_thirdJet_of_fourier_prices
    P M (ρ := 8) (T := 9) (by norm_num) (by norm_num) hα.le hαsmall hαζ hζδ hδ hC hD hD hL
  have hAuxOrbit := eventually_carrierReopened_envelopeOrbit_of_old_source_weights c hJ
    (η := α) le_rfl hξ hα.le hακ (hκ.trans (by norm_num))
  have hMoments := eventually_carrierOfferFourierReopening_entrance_moments c hJ hJφ'
    (η := α) le_rfl hξ hα.le hακ (hκ.trans (by norm_num))
  let B₃ := max B' B₂
  have hC₀ : B' ≤ B₃ := le_max_left _ _
  have hC₁ : B₂ ≤ B₃ := le_max_right _ _
  have hSmall : Tendsto (fun S : ℝ => S ^ (-1 + δ)) atTop (𝓝 0) := by
    simpa only [show -1 + δ = -(1 - δ) by ring] using
      (tendsto_rpow_neg_atTop (show 0 < 1 - δ by linarith))
  refine ⟨B₃,K₀,K₁,J,K,Jφ,hB'.trans hC₀,hK₀,hK₁,hJ,?_⟩
  filter_upwards [hFlight,hOrd,hWhole,hAuxOrbit,hMoments,eventually_ge_atTop (1 : ℝ),
    eventually_reopenedConfiguration_lt_canonicalSpeed (C := CZ) hζδ,
    hSmall.eventually_lt_const (lt_min hε hεFlight)] with S hFlight hOrd hWhole hAuxOrbit hMoments hS hMargin hSmallConfig
  intro Q hSQ hQ
  obtain ⟨Djet,hDjet,hWhole⟩ := hWhole.2 Q hSQ hQ
  refine ⟨Djet,hDjet,?_⟩
  intro d hd
  obtain ⟨a,Z,hSolves,hAux,hGraph,hSmall,hFlight,⟨E₀,G,hZ,hSelected,hOld⟩,hOffers⟩ := hFlight Q hSQ hQ d hd
  subst Z
  refine ⟨a,_,hSolves,auxPrice_mono hAux le_rfl (mul_le_mul_of_nonneg_right hC₀ (sq_nonneg _)),
    hGraph.mono hC₀,hSmall,fun θ => ⟨globalSlab_mono_price hS hC₀ (hFlight θ).1,(hFlight θ).2⟩,
    ⟨E₀,G,rfl,hSelected,hOld⟩,?_⟩
  intro t ht v hv
  obtain ⟨R,hSource,⟨φ,hφm,hφHigh,hφPrice,hφRead⟩,hProof,hEntrance⟩ := hOffers t ht v hv
  have hOrbit := hAuxOrbit R hv hSource.1 hSource.2.1 hSource.2.2
  have hAuxSmooth : ∀ θ j, ContDiff ℝ (∞ : ℕ∞ω) (auxiliarySlot (R.auxiliary θ) j) := by
    have h := reconstructedAux_smooth_of_translationOrbit R.graph
      (contDiff_physicalOrbit_of_envelopeOrbit hOrbit)
    exact fun θ j => h θ _ (auxiliarySlot_mem _ j)
  obtain ⟨E,hRates,hMean,hCharge⟩ := hEntrance (-1)
  obtain ⟨hConfigMom,hAllRateMom⟩ := hMoments hv ⟨φ,hφm,hφPrice,hφRead⟩ ⟨φ,hφm,hφHigh,hφRead⟩
    (fun θ => (hProof θ).1) R hSource.1 hSource.2.1 hSource.2.2 E
    (hOrd.1.trans_lt ENNReal.ofReal_lt_top) (hOrd.2.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨F,_,_,U,_,hNew,hGerms,_,_,_,hConfig,_,hSecond,hJet,hSmooth⟩ :=
    hWhole E hOrd.1 hOrd.2 hRates
    (fun j x i n hn => hMean j x i n (hn.trans (by decide)))
    (fun θ => (hProof θ).2.1) (fun θ => (hProof θ).2.2.2.1)
  have htOld : t+1 ∈ Ioo (-7 : ℝ) 7 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hNear θ (p : Four) (hp : p ∈ carrierSignedSlab 8) :
      ‖fun j => carrierField (F θ) j p‖ < min ε εFlight := by
    obtain ⟨hg,hφ⟩ := hGerms p.2 θ p (carrierConeRegion_own_centre hp)
    have hValue : (fun j => carrierField (F θ) j p) = fun j => (U p.2).configurationField θ j p := by
      funext j
      rw [← CarrierUncutEvolution.field_development]
      exact (carrierField_readout_eq_of_development_germs hg hφ j).1
    rw [hValue]
    exact (hConfig p.2 p.1 (Ioo_subset_Icc_self hp.1) θ p.2).trans_lt (hMargin.trans hSmallConfig)
  have hReopened θ := (CarrierWholeSpaceSlab.reopened_at_physicalDate E hOld htOld
    hv (by norm_num) hNew θ (hProof θ).2.1 (hProof θ).2.2.2.2).1
  have hAfter θ := globalSlab_mono_price hS hC₁
    (carrierReopenedAtDate_globalSlab (by norm_num) ht (hSecond θ))
  have hCharges θ (p : Four) (hp : Lab.Flight c (carrierCanonicalDevelopment (G θ)) (Icc (-2) 5) p)
      (hBound : ‖p‖ ≤ K₀ * weakScale S ^ 2) :
      ∃ q : Four, Lab.EndCharge c (carrierReopenedAtDate t (F θ)) t q ∧
        ‖q‖ ≤ (K₀ + K₁) * weakScale S ^ 2 ∧
        |q.1 - p.1| ≤ K₁ * weakScale S ^ 3 * S ^ δ ∧
        ‖q - p‖ ≤ K₁ * weakScale S ^ 3 * S ^ (3 * α : ℝ) ∧
        Lab.Flight c (carrierReopenedAtDate t (F θ)) (Icc t 5) q := by
    obtain ⟨q,hq,hNorm,hEnergy,hMomentum⟩ := hCharge θ p hp hBound
    have hMoveCharge := (CarrierWholeSpaceSlab.reopened_at_physicalDate E hOld htOld
      hv (by norm_num) hNew θ (hProof θ).2.1 (hProof θ).2.2.2.2).2
    refine ⟨q,hMoveCharge q hq,hNorm,hEnergy,hMomentum,?_⟩
    have hElapsed : Icc (0 : ℝ) 7 ⊆ Ioo (-8) 8 := by
      intro s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hSmooth := (hSmooth fun o b _ _ =>
      E.localizedWeightedMoments_of_modeSourceNorm_one hConfigMom (fun j m => (hAllRateMom (0,j) m).1) b).2 θ
    have hEnd := hConserve R hJ hv hAuxSmooth E hNew hElapsed (by norm_num) θ hp ht
      (hProof θ).1 (hProof θ).2.1
      (fun n i j => fun p hp => (hSmooth.metric p hp.1 i j n).contDiffWithinAt)
      (fun n p hp => (hSmooth.scalar p hp.1 n).contDiffWithinAt)
      (fun p hp => (hNear θ p hp).trans_le (min_le_right _ _)) Djet hDjet
      (fun s hs x j w hw hw' => hJet θ (s,x) ⟨hElapsed hs,mem_univ _⟩ j w hw hw') hq
    exact carrierReopenedAtDate_flight hEnd fun s hs =>
      ⟨sub_nonneg.mpr hs.1, by linarith [hs.2, ht.1]⟩
  refine ⟨R,E,F,hNew,fun θ p hp => (hNear θ p hp).trans_le (min_le_left _ _),hJet,
    fun θ => ⟨hReopened θ,hAfter θ,hCharges θ⟩,?_⟩
  let C := max (max (B+1) B₃) (max (K₀ + K₁) K₁)
  refine carrierEstimates_of_conserved_flights (C := C) hS
    ((le_add_of_nonneg_right zero_le_one).trans
      ((le_max_left _ _).trans (le_max_left _ _))) ((le_max_right _ _).trans (le_max_left _ _)) hK₁
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    (by linarith) hκδ hd hv hSolves (auxPrice_mono hAux le_rfl
      (mul_le_mul_of_nonneg_right hC₀ (sq_nonneg _))) R.auxiliary_price hSmall fun θ => ?_
  obtain ⟨hBefore,p,hpBound,hp⟩ := hFlight θ
  obtain ⟨q,_,hqBound,hEnergy,_,hSecondFlight⟩ := hCharges θ p hp hpBound
  exact ⟨globalSlab_mono_price hS hC₀ hBefore,hReopened θ,hAfter θ,
    p,q,hp,hSecondFlight,hpBound,hqBound,hEnergy⟩

set_option maxRecDepth 6500 in
set_option maxHeartbeats 4000000 in
/-- The stationary-selected first flight has one actual harmonic second
development for every allowed changed offer. The closed physical wait
from the offer to five lies strictly inside the comparison. The
second entrance carries the actual cubic ADM energy difference and the common weak slab estimates. -/
theorem eventually_exists_carrierFirstFlight_chargedSecondSlab (c : Constants)
    {B η δ α ξ κ ε : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1)
    (hα : 0 < α) (hαsmall : α < 1/4000) (hξ : ξ ≤ α)
    (hακ : 3*α < κ) (hκ : κ < 1/2) (hκδ : κ ≤ δ) (hε : 0 < ε) :
    ∃ B' K₀ K₁ : ℝ, ∃ J V W : ℝ≥0∞, 0 ≤ B' ∧ 0 ≤ K₀ ∧ 0 ≤ K₁ ∧ J < (∞ : ℝ≥0∞) ∧
      ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S*Real.log S^(1/20 : ℝ) →
      ∃ Djet ≥ (0 : ℝ), ∀ d : CarrierData, CarrierInput S Q B d →
        ∃ (a : ℝ → Aux) (Z : ℝ → Development),
          QG.Canonical.solvesCarrier c Q d a Z ∧ auxPrice Q 12 a (B'*weakScale S^2) ∧
          CarrierEntranceGraph Q S B' a ∧ S^(-1+δ) < 1 ∧
          (∀ θ, Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S^(-1+δ)) ∧
            ∃ p : Four, ‖p‖ ≤ K₀*weakScale S^2 ∧ Lab.Flight c (Z θ) (Icc (-2) 5) p) ∧
          ∀ t ∈ Icc (-2 : ℝ) 5, ∀ v, RestartInput S ξ v →
            ∃ (R : CarrierOfferFourierReopening c S Q α κ J v Z t)
              (E : CarrierReopenedFourierEntrance c Q t (-1) v Z R.auxiliary
                (V * reopenedFourierValueBudget c J W S α ξ κ)
                (V * reopenedFourierRateBudget c J S α ξ κ))
              (F : ℝ → Development),
              CarrierWholeSpaceSlab c 8 E.extension F ∧
              (∀ θ p, p ∈ carrierSignedSlab 8 → ‖fun j => carrierField (F θ) j p‖ < ε) ∧
              (∀ θ p, p ∈ carrierSignedSlab 8 →
                ∀ (j : ReducedComponent) (w : List Index), w ≠ [] → w.length ≤ 3 →
                  ‖exteriorD4Word w (carrierField (F θ) j) p‖ ≤ Djet) ∧
              ∀ θ, Reopened c v (Z θ) (carrierReopenedAtDate t (F θ)) t (R.auxiliary θ) ∧
                Lab.GlobalSlab c (carrierReopenedAtDate t (F θ)) (Icc t 5) S B' (S^(-1+δ)) ∧
                ∀ p : Four, Lab.Flight c (Z θ) (Icc (-2) 5) p →
                  ‖p‖ ≤ K₀*weakScale S^2 →
                  ∃ q : Four, Lab.EndCharge c (carrierReopenedAtDate t (F θ)) t q ∧
                    ‖q‖ ≤ (K₀+K₁)*weakScale S^2 ∧
                    |q.1-p.1| ≤ K₁*weakScale S^3*S^δ ∧
                    ‖q-p‖ ≤ K₁*weakScale S^3*S^(3*α : ℝ) := by
  obtain ⟨A,K₀,K₁,J,V,W,hA,hK₀,hK₁,hJ,hFlight⟩ :=
    eventually_exists_carrierFirstFlight_chargedSecondSlab_selected c
      hB hη hηδ hδ hα hαsmall hξ hακ hκ hκδ hε
  refine ⟨A,K₀,K₁,J,V,W,hA,hK₀,hK₁,hJ,hFlight.mono fun S hFlight Q hSQ hQ => ?_⟩
  obtain ⟨Djet,hDjet,hData⟩ := hFlight Q hSQ hQ
  refine ⟨Djet,hDjet,fun d hd => ?_⟩
  obtain ⟨a,Z,hSolves,hAux,hGraph,hSmall,hFirst,_,hOffer⟩ := hData d hd
  refine ⟨a,Z,hSolves,hAux,hGraph,hSmall,hFirst,fun t ht v hv => ?_⟩
  obtain ⟨R,E,F,hF,hNear,hJet,hSecond,_⟩ := hOffer t ht v hv
  refine ⟨R,E,F,hF,hNear,hJet,fun θ => ?_⟩
  obtain ⟨hOpen,hSlab,hCharge⟩ := hSecond θ
  refine ⟨hOpen,hSlab,fun p hp hP => ?_⟩
  obtain ⟨q,hq,hQ,hEnergy,hMomentum,_⟩ := hCharge p hp hP
  exact ⟨q,hq,hQ,hEnergy,hMomentum⟩

/-- At any fixed positive tolerance exponent one common constant controls both
physical waits, for every admitted carrier and every sufficiently small restart
exponent. The first development is selected before the offer and the restart. -/
theorem eventually_exists_carrierEstimates (c : Constants) {B δ ξ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hξ : ξ ≤ min (δ/8) (1/8000)) :
    ∃ C > B, ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ,
      S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      ∀ d : CarrierData, CarrierInput S Q B d → ∃ Z : ℝ → Development,
        ∀ t ∈ Icc (-2 : ℝ) 5, ∀ v, RestartInput S ξ v → ∃ Z' : ℝ → Development,
          QG.Canonical.CarrierEstimates c S Q C δ t d v Z Z' := by
  let α := min (δ/8) (1/8000)
  have hα : 0 < α := lt_min (by positivity) (by norm_num)
  have hαδ : α ≤ δ/8 := min_le_left _ _
  have hα₁ : α ≤ 1/8000 := min_le_right _ _
  obtain ⟨B',K₀,K₁,J,V,W,_,_,_,_,hSlab⟩ :=
    eventually_exists_carrierFirstFlight_chargedSecondSlab_selected c (η := α) (κ := 4*α)
      hB hα (by linarith) hδ₁ hα (by linarith) hξ (by linarith) (by linarith)
      (by linarith) zero_lt_one
  let C := max (max (B+1) B') (max (K₀+K₁) K₁)
  refine ⟨C,(lt_add_of_pos_right B zero_lt_one).trans_le
    ((le_max_left _ _).trans (le_max_left _ _)),hSlab.mono fun S hSlab Q hSQ hQ d hd => ?_⟩
  obtain ⟨_,_,hData⟩ := hSlab Q hSQ hQ
  obtain ⟨_,Z,_,_,_,_,_,_,hOffer⟩ := hData d hd
  refine ⟨Z,fun t ht v hv => ?_⟩
  obtain ⟨_,_,F,_,_,_,_,hCarrier⟩ := hOffer t ht v hv
  exact ⟨fun θ => carrierReopenedAtDate t (F θ),hCarrier⟩

end QG.Scalar.Geometry.AuxiliaryPrice
