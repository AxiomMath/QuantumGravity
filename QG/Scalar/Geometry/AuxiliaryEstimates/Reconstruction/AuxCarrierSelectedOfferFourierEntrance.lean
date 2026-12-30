import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierSelectedOfferScalar
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierReceiver
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierGlobalOfferReopen
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferSlice

/-! The same cubic graph supplies the harmonic Fourier entrance on the
selected physical first flight and its exact changed-slice residual. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- Value and rate budgets of the reopened affine harmonic entrance. -/
def reopenedFourierValueBudget (c : Constants) (J Jφ : ℝ≥0∞) (S η ξ κ : ℝ) : ℝ≥0∞ :=
  max (periodicValueBall (carrierOfferValueBudget J S η + carrierRestartBudget c S ξ)
      (carrierReopenRadius S κ))
    (carrierOfferValueBudget Jφ S η + ENNReal.ofReal (weakScale S^2 * S^ξ))

def reopenedFourierRateBudget (c : Constants) (J : ℝ≥0∞) (S η ξ κ : ℝ) : ℝ≥0∞ :=
  periodicRateBall (carrierOfferRateBudget J S η + carrierRestartBudget c S ξ) (carrierReopenRadius S κ)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 8000000 in
/-- Consume the common solved graph without any new auxiliary solve. -/
theorem eventually_carrierOfferFourierReopening_entrance (c : Constants) {J Jφ : ℝ≥0∞}
    (hJ : J < ∞) (hJφ : Jφ < ∞) {η ξ α κ : ℝ} (hη : η ≤ α) (hξ : ξ ≤ α)
    (hα : 0 ≤ α) (hgap : 3 * α < κ) (hκ : κ < 3 / 2) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ᶠ S : ℝ in atTop, ∀ Q (Z : ℝ → Development) t τ v,
      RestartInput S ξ v → CarrierDevelopedOfferScalar Q S η Jφ Z t →
      (∀ θ, RegularOfferDensity c (fun x => offerDensityValues (Z θ) (t,x))
        (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x))) →
      ∀ F : CarrierOfferFourierReopening c S Q η κ J v Z t,
      Nonempty (CarrierReopenedFourierEntrance c Q t τ v Z F.auxiliary
        (K * reopenedFourierValueBudget c J Jφ S η ξ κ) (K * reopenedFourierRateBudget c J S η ξ κ)) := by
  obtain ⟨ε,δ,K,hε,hδ,hK,hEntrance⟩ := exists_reopenedOffer_fourierEntrance c
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  have hef : e < ∞ := (min_le_right _ _).trans_lt ENNReal.one_lt_top
  let n := auxFourierNormalization
  have hn : 0 < n := Real.rpow_pos_of_pos (by positivity) _
  let a := min δ (n * e.toReal)
  have ha : 0 < a := lt_min hδ (mul_pos hn (ENNReal.toReal_pos he.ne' hef.ne))
  have hξ₁ : ξ < 1 := by linarith
  have hη₁ : η < 1 := by linarith
  have hLim (p : ℝ) (hp : p < 1) : Tendsto (fun S : ℝ => ENNReal.ofReal (S^p * weakScale S^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_carrierOffer_quadratic hp)
  have hScalar : Tendsto (fun S => carrierOfferValueBudget Jφ S η +
        ENNReal.ofReal (weakScale S^2 * S^ξ)) atTop (𝓝 0) := by
    have hξLim : Tendsto (fun S : ℝ => ENNReal.ofReal (weakScale S^2 * S^ξ)) atTop (𝓝 0) := by
      simpa only [mul_comm] using hLim ξ hξ₁
    simpa only [carrierOfferValueBudget, mul_zero, zero_add] using
      (ENNReal.Tendsto.const_mul (hLim η hη₁) (Or.inr hJφ.ne)).add hξLim
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_carrierReopen_cubicBall c 20 (K := 0) (by simp) hJ
      (r := 1) zero_lt_one ha hη hξ hα hgap hκ,
    hScalar.eventually_lt_const he] with S hSmall hScalar
  intro Q Z t τ v hv hφ hOld F
  obtain ⟨φ₀,hφm,hφn,hφr⟩ := hφ
  let B := periodicValueBall (carrierOfferValueBudget J S η + carrierRestartBudget c S ξ) (carrierReopenRadius S κ)
  let T := reopenedFourierValueBudget c J Jφ S η ξ κ
  have hw : carrierOfferRateBudget J S η < ∞ := ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top
  have hNear := hSmall.2.1
  have hNorm : ‖(auxFourierNormalization : ℂ)‖ₑ = ENNReal.ofReal n := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hn.le]
  have hB : B < e := by
    have hx := hNear.trans_le (ENNReal.ofReal_le_ofReal (min_le_right δ (n * e.toReal)))
    rw [ENNReal.ofReal_mul hn.le, ENNReal.ofReal_toReal hef.ne, ← hNorm] at hx
    exact lt_of_not_ge fun h => hx.not_ge (mul_le_mul_right h _)
  have hT : T < e := max_lt hB hScalar
  have hCompat (θ : ℝ) : DensityCauchySpatialRates (fun x => offerDensityValues (Z θ) (t,x))
      (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x)) :=
    ⟨fun x k i j => ((hOld θ).jets.metric x k i j).symm,
      fun x k => ((hOld θ).jets.lapse x k).symm,
      fun x k j => ((hOld θ).jets.shift x k j).symm,
      fun x k => ((hOld θ).jets.scalar x k).symm⟩
  exact hEntrance (τ := τ) hv F.graph_real F.graph_bound F.values F.rates φ₀
    (carrierOfferValueBudget J S η) (carrierOfferRateBudget J S η) (carrierOfferValueBudget Jφ S η)
    F.values_measurable F.rates_measurable hφm F.values_bound F.rates_one_bound F.rates_two_bound hφn
    F.values_readout F.rates_readout hφr hCompat (fun θ => (hOld θ).metricSymm) (fun θ => (hOld θ).momentumSymm)
    (hT.trans hef) (hT.le.trans (min_le_left _ _)) hw (hNear.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))

set_option maxRecDepth 6500 in
set_option maxHeartbeats 9000000 in
/-- Start with the selected stationary entrance and the common global first
flight. At every offer date and for each admissible restart, one cubic
auxiliary gives both the weak residual and the exact reduced Fourier entrance. -/
theorem exists_eventually_carrierWholeSpace_fourierReopen_of_stationaryWindow (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B ρ T α ξ κ : ℝ}
    (hB : 0 ≤ B) (W : CarrierStationaryWindow c B) (hρ : 0 < ρ) (hρT : ρ < T)
    (hα : 0 < α) (hξ : ξ ≤ α) (hgap : 3 * α < κ) (hκ : κ < 3 / 2) :
    ∃ A : ℝ, ∃ J Jφ K : ℝ≥0∞, 0 ≤ A ∧ J < ∞ ∧ Jφ < ∞ ∧ K < ∞ ∧ ∀ᶠ S : ℝ in atTop,
      ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a₀ : ℝ → Aux) (E : CarrierEntranceSlice c Q d a₀) (F : ℝ → Development),
        auxPrice Q 45 a₀ (A*weakScale S^2) ∧ CarrierEntranceGraph Q S A a₀ ∧
        selectedCarrierEntrance (S := S) (Q := Q) W d = some (a₀,E.development) ∧
        CarrierWholeSpaceSlab c ρ E.development F ∧
        ∀ (G : ℝ → Development), CarrierWholeSpaceSlab c ρ E.development G →
          ∀ t, t+1 ∈ Ioo (-ρ) ρ → ∀ v, RestartInput S ξ v →
            let Z := fun θ => carrierCanonicalDevelopment (G θ)
            ∃ R : CarrierOfferFourierReopening c S Q α κ J v Z t,
              ∀ τ, Nonempty (CarrierReopenedFourierEntrance c Q t τ v Z R.auxiliary
                (K * reopenedFourierValueBudget c J Jφ S α ξ κ) (K * reopenedFourierRateBudget c J S α ξ κ)) := by
  obtain ⟨A,J,Jφ,hA,hJ,hJφ,hOffers⟩ :=
    exists_eventually_carrierWholeSpace_offerWithScalar_of_stationaryWindow c P M hB W hρ hρT hα (by linarith)
  have hReopen := eventually_carrierDevelopedOffer_fourierReopen c hJ le_rfl hξ hα.le hgap hκ
  obtain ⟨K,hK,hEntrance⟩ := eventually_carrierOfferFourierReopening_entrance c hJ hJφ le_rfl hξ hα.le hgap hκ
  refine ⟨A,J,Jφ,K,hA,hJ,hJφ,hK,?_⟩
  filter_upwards [hOffers,hReopen,hEntrance] with S hOffers hReopen hEntrance
  intro Q hSQ hQ d hd
  obtain ⟨a₀,E,F,hAux,hGraph,hSelect,hSlab,hOffer⟩ := hOffers Q hSQ hQ d hd
  refine ⟨a₀,E,F,hAux,hGraph,hSelect,hSlab,?_⟩
  intro G hG t ht v hv
  let Z := fun θ => carrierCanonicalDevelopment (G θ)
  obtain ⟨hSource,hScalar⟩ := hOffer G hG t ht
  have hOld θ := carrierWholeSpace_oldOfferDensity_regular hG ht θ
  obtain ⟨R⟩ := hReopen Q Z t hSource (fun θ => (hOld θ).detPos) v hv
  exact ⟨R,fun τ => hEntrance Q Z t τ v hv hScalar hOld R⟩

end QG.Scalar.Geometry.AuxiliaryPrice
