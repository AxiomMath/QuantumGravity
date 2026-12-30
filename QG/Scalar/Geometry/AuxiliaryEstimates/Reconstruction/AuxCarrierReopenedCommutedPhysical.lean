import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedReachedSource

/-! On the actual old comparison, the reopened physical mean has the signed quadratic budget. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 6500
set_option maxHeartbeats 9500000

theorem exists_eventually_reopened_physical_mean_derivatives
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    {J : ℝ≥0∞} (hJ : J < ∞)
    {B ρ η β ξ α κ : ℝ} (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hη : 0 ≤ η)
    (hηα : 2*η ≤ α) (hα : α < 1/2) (hβ : β ≤ α) (hξ : ξ ≤ α) (hκ : κ < 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ S : ℝ in atTop,
    ∀ {Q t τ : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
      {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
      {V : ReducedComponent → ModeDensity} {G : ReducedRate → ModeDensity},
    CarrierAffineEntrancePrices P M Q (weakScale S) B a v₀ V G →
    CarrierUncutComparison S B U u →
    CarrierOrdinaryFortyFour S η (Icc (-ρ) ρ) U.state →
    (∀ᶠ n : ℕ in atTop, CarrierOrdinaryFortyFour S η (Icc (-ρ) ρ) (u n)) →
    (∀ j, CarrierSlowBound Q 1 (G (0,j))
      (ENNReal.ofReal B * ENNReal.ofReal (weakScale S^2))) →
    t+1 ∈ Ioo (-ρ) ρ →
    ∀ {v : CarrierData}, RestartInput S ξ v →
    ∀ {Z : ℝ → Development} (F : CarrierOfferFourierReopening c S Q β κ J v Z t)
      {E₀ W : ℝ≥0∞} (E : CarrierReopenedFourierEntrance c Q t τ v Z F.auxiliary E₀ W),
    W < ∞ →
    (∀ θ x j, carrierField (Z θ) j =ᶠ[𝓝 ((t,x) : ScalarModel.Four)] carrierField (U.canonicalDevelopment θ) j) →
    (∀ θ, HasDensityCauchyJet c (fun x => offerDensityValues (Z θ) (t,x))
      (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x)) t (Z θ)) →
    ∀ j x i (d : ℕ), d ≤ 11 →
      ‖iteratedDeriv d (fun s : ℝ => (carrierPhaseMean (2 * Real.pi)
        (fun θ => d4 (carrierField (E.extension θ) j) 0 (τ, x + s • axis i)) : ℂ)) 0‖ ≤
      D*(S^α * weakScale S^2) := by
  have hα₀ : 0 ≤ α := by linarith
  obtain ⟨C,hC,hSource⟩ := exists_eventually_firstFlight_commuted_forcing_budget P M hB hη hηα hα
  obtain ⟨D₀,hD₀,hPrice⟩ := exists_eventually_reopened_physical_mean_derivatives_of_commuted_source
    (c := c) (η := η) hJ hα₀ hα hβ hξ hκ
  let N := ‖(auxFourierNormalization : ℂ)‖
  let D := N*B + ρ*(C+ρ*C) + D₀
  have hN : 0 ≤ N := norm_nonneg _
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨D,hD,?_⟩
  filter_upwards [hPrice,hSource,eventually_ge_atTop (1 : ℝ)] with S hPrice hSource hS
  intro Q t τ a v₀ U u V G hEntry hCompare hOrd hCutOrd hSlow ht v hv Z F E₀ W E hW hGerm hOld
    j x i d hd
  let H := S^α * weakScale S^2
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hH₀ : weakScale S^2 ≤ H :=
    le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow hS hα₀)
  have hL := ENNReal.mul_lt_top (a := ENNReal.ofReal B) (b := ENNReal.ofReal (weakScale S^2))
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have h := hPrice hCompare hOrd hCutOrd G hEntry.rateRep hEntry.gradient
    hL hSlow ht hv F E hW hGerm hOld (mul_nonneg hC hH) (mul_nonneg hC hH)
    (hSource hEntry hCompare hCutOrd) j x i d hd
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal (sq_nonneg _)] at h
  refine h.trans ?_
  change N*(B*weakScale S^2) + ρ*(C*H + ρ*(C*H)) + D₀*H ≤ D*H
  calc
    _ ≤ N*(B*H) + ρ*(C*H + ρ*(C*H)) + D₀*H :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH₀ hB) hN) le_rfl) le_rfl
    _ = _ := by dsimp only [D]; ring

end QG.Scalar.Geometry.AuxiliaryPrice
