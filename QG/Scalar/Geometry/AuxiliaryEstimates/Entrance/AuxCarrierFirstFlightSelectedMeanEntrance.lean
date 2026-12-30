import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineContinuation
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineLowerChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierSelectedAffineEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineUncut

/-! Keep the chosen stationary entrance while selecting the global
cutoff trajectories and their common uncut limit. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 6500 in
set_option maxHeartbeats 9000000 in
theorem exists_eventually_carrierAffineUncut_with_mean_entrance_of_stationaryWindow (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B ρ T η : ℝ}
    (hB : 0 ≤ B) (W : CarrierStationaryWindow c B) (hρ : 0 < ρ) (hρT : ρ < T) (hη : 0 < η) :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ᶠ S : ℝ in atTop,
      ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a₀ : ℝ → Aux) (E : CarrierEntranceSlice c Q d a₀)
        (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
        (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity)
        (U : CarrierUncutEvolution c P M Q ρ a v₀) (u : ℕ → ℝ → CylinderReducedState),
        auxPrice Q 45 a₀ (A*weakScale S^2) ∧ CarrierEntranceGraph Q S A a₀ ∧
        E.AgreesOn V G univ ∧
        selectedCarrierEntrance (S := S) (Q := Q) W d = some (a₀,E.development) ∧
        CarrierAffineEntrancePrices P M Q (weakScale S) D a v₀ V G ∧
        CarrierUncutComparison S D U u ∧ CarrierOrdinaryFortyFour S η (Icc (-ρ) ρ) U.state ∧
        (∀ k, modeSourceNorm 1 1 (G k) ≤ ENNReal.ofReal (D*weakScale S)) ∧
        (∀ j, CarrierSlowBound Q 1 (G (0,j)) (ENNReal.ofReal D * ENNReal.ofReal (weakScale S^2))) ∧
        (∀ᶠ n : ℕ in atTop, CarrierOrdinaryFortyFour S η (Icc (-ρ) ρ) (u n)) := by
  classical
  obtain ⟨A,D,hA,hD,hEntry⟩ := exists_eventually_carrierAffineEntrance_of_stationaryWindow c P M hB W
  let γ := min (1/2000 : ℝ) (η/100)
  let β := min (1/200 : ℝ) (η/2)
  have hγ : 0 < γ := lt_min (by norm_num) (by positivity)
  have hβ : 0 < β := lt_min (by norm_num) (by positivity)
  have hγ₁ : γ ≤ 1/2000 := min_le_left _ _
  have hβ₁ : β < 1/100 := (min_le_left _ _).trans_lt (by norm_num)
  have hη' : 44*γ+β ≤ η := by
    have hγ' : γ ≤ η/100 := min_le_right _ _
    have hβ' : β ≤ η/2 := min_le_right _ _
    linarith
  have hContinue := eventually_exists_carrierAffineCutoff_reached_fortyFour P M
    hγ hγ₁ hβ hβ₁ hD hD hD (C₁ := ENNReal.ofReal D) ENNReal.ofReal_lt_top
    (hρ.trans hρT) hD (s := 2) le_rfl (by decide)
  have hLower := eventually_carrierAffineReachedCutoffAt_of_highCaps P M (B := D) hγ₁ hβ₁
  have hUncut := eventually_exists_carrierAffine_uncut_of_reached_fortyFour P M hD hρ hγ.le hη'
  refine ⟨A,D,hA,hD,?_⟩
  filter_upwards [hEntry,hContinue,hLower,hUncut,eventually_ge_atTop (1 : ℝ)] with
    S hEntry hContinue hLower hUncut hS
  intro Q hSQ hQmax d hd
  obtain ⟨a₀,E,a,v₀,V,G,F,z₀,gTail,hAux,hGraph,hTrace,hSelect,hPrices,hFm,hGm,hFp,hG₁,hSlow,
    hz,hSplit,hTail⟩ := hEntry Q d hd
  have he : 0 ≤ S^(-1/2000 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hS) _
  have he₁ : S^(-1/2000 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS (by norm_num)
  have hε : 0 ≤ S^(-γ) := Real.rpow_nonneg (zero_le_one.trans hS) _
  have hε₁ : S^(-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS (neg_nonpos.mpr hγ.le)
  have hSmall : ∀ j, modeSourceNorm 1 1 (sourceDensity 2 (a j)) < ∞ :=
    fun j => ((modeSourceNorm_order_mono (by decide : 1 ≤ 44) 1 _).trans
      (hPrices.valuePrice j)).trans_lt ENNReal.ofReal_lt_top
  have hSlow₁ j : CarrierSlowBound Q 1 (G (0,j)) (ENNReal.ofReal D * ENNReal.ofReal (weakScale S^2)) := by
    rw [← ENNReal.ofReal_mul hD]
    exact hSlow j 1 (Or.inl rfl)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hContinue Q hSQ hQmax)
  have hPath n (hn : N ≤ n) := hN n hn a z₀ v₀ gTail F (fun j => G (0,j))
    hPrices.valueSymm hPrices.rateReality hPrices.rateSymm hPrices.valueReality hSmall
    hPrices.coefficientFit hPrices.massFit hPrices.valuePrice hPrices.pointFit hPrices.spatialRatePrice
    hPrices.gradient hPrices.ordinaryEntry hFm (fun j => hGm (0,j)) hz (fun j => hPrices.rateRep (0,j))
    hFp (fun j => hSlow j 2 (Or.inr rfl)) (fun j => hG₁ (0,j)) hSlow₁
    (hSplit n) (hTail _ hε hε₁ n) (hPrices.ratePrice _ hε hε₁ le_rfl)
  let u (n : ℕ) : ℝ → CylinderReducedState := if hn : N ≤ n then (hPath n hn).choose else 0
  have hUncut := hUncut Q a v₀ u hPrices.valueNorm
    (fun j => (modeSourceNorm_order_mono (by decide : 8 ≤ 44) 1 _).trans (hPrices.valuePrice j))
    (hPrices.ratePrice _ he he₁ (by decide : 5 ≤ 22)) hPrices.valueReality hPrices.valueSymm
  obtain ⟨U,hCompare,hOrd⟩ := hUncut <| eventually_atTop.2 ⟨N,fun n hn => by
    have hu : u n = (hPath n hn).choose := dite_eq_left hn
    rw [hu]
    refine ⟨(hPath n hn).choose_spec.1,fun t ht => ?_⟩
    have ht' : t ∈ Ioo (-T) T := abs_lt.mp ((abs_le.mpr ht).trans_lt hρT)
    obtain ⟨hFlow,hR,hS,_,_,_,hRows,hCut,hComp,hE,hH⟩ := (hPath n hn).choose_spec.2 t ht'
    exact ⟨hLower Q n a _ t hFlow hR hS hCut hRows hE hH,hComp,hE,
      (le_add_of_nonneg_left (mul_nonneg hD (sq_nonneg (weakScale S)))).trans hH⟩⟩
  refine ⟨a₀,E,a,v₀,V,G,U,u,hAux,hGraph,hTrace,hSelect,hPrices,hCompare,hOrd,hG₁,hSlow₁,?_⟩
  refine eventually_atTop.2 ⟨N,fun n hn => ?_⟩
  have hu : u n = (hPath n hn).choose := dite_eq_left hn
  have hμ := weakScale_nonneg hS
  let μ := weakScale S
  let ε := S ^ (-γ)
  have hCaps t (ht : t ∈ Icc (-ρ) ρ) := (hPath n hn).choose_spec.2 t
    (abs_lt.mp ((abs_le.mpr ht).trans_lt hρT))
  constructor
  · intro t ht j
    obtain ⟨_,_,_,_,_,_,_,hCut,_,_,hH⟩ := hCaps t ht
    have h := carrierReachedConfigurationHigh_bounds ε 22 n ((hPath n hn).choose t) j
    rw [hCut (.inl j)] at h
    have hPrice := h.trans (ENNReal.ofReal_le_ofReal
      ((le_add_of_nonneg_left (mul_nonneg hD (sq_nonneg μ))).trans hH))
    rw [hu]
    exact cylinderOrdinaryFortyFour_le_of_rescaled hS hγ.le hη' (sq_nonneg μ) _ hPrice
  · intro t ht k
    obtain ⟨_,_,_,_,_,_,hRows,hCut,_,hE,_⟩ := hCaps t ht
    let w := (hPath n hn).choose t
    have h := enorm_carrierSymmetricEnergySq_controls_rate ε 22 n
      (cylinderUndividedTimeTail P M 2 (configurationSources 2 n a w))
      (fun k => w (.inr k)) hRows k
    rw [show cylinderCut n (w (.inr k)) = w (.inr k) from hCut (.inr k)] at h
    have hPrice := h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hE (by norm_num)))
    rw [show 2 * (S^β*μ) = S^β*(2*μ) by ring] at hPrice
    rw [hu]
    have hOrd := cylinderOrdinaryFortyFour_le_of_rescaled hS hγ.le hη'
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hμ) _ hPrice
    rw [show S ^ η * (2 * weakScale S) = 2 * S ^ η * weakScale S by ring] at hOrd
    exact hOrd

end QG.Scalar.Geometry.AuxiliaryPrice
