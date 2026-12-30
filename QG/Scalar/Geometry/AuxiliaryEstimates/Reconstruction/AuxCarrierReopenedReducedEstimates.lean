import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedReducedLocalFlow
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowBootstrap
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierGlobalDuhamelEntrance

/-! The affine Duhamel entrance and the precise remaining inputs of the
maintained frozen-split rate estimate. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

/-- The configuration increment has zero initial position. The fixed
spatial derivatives enter the wave equation through their own cutoff
densities, and the actual initial time rate is retained. -/
theorem reopenedReduced_increment_eq_duhamel {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (n : ℕ) {Q t τ : ℝ}
    {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
    {E : CarrierReopenedFourierEntrance c Q t τ v Z a B W}
    (R : CarrierReopenedReducedInputs E) (u : ℝ → CylinderReducedState)
    (h₀ : u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (R.velocity k)))
    (j : ReducedComponent) (s : ℝ)
    (hu : ∀ x ∈ uIcc 0 s,
      let A := configurationSources 2 n R.configuration (u x)
      HasDerivAt u (cylinderCompressedField P M 2 n Q R.configuration (u x)) x ∧
      P.Fits 2 A ∧ M.Fits 2 A ∧ ‖cylinderMassSource M 2 A‖ < 1 ∧
      (∀ k, cylinderCut n (u x k) = u x k) ∧
      (∀ (i : Axis) k, u x (.inr (i.succ,k)) = cylinderCut n (R.velocity (i.succ,k)) +
        cylinderCutDerivative Q n i (u x (.inl k)))) :
    u s (.inl j) = cylinderCutWaveSine Q n s (cylinderCut n (R.velocity (0,j))) +
      ∫ x in 0..s, cylinderCutWaveSine Q n (s-x)
        (cylinderCompressedWaveForcing P M 2 n Q R.configuration (u x) j +
          ∑ i : Axis, cylinderCutDerivative Q n i (cylinderCut n (R.velocity (i.succ,j)))) := by
  have hs := hu s (right_mem_uIcc (a := (0 : ℝ)) (b := s))
  have he := cylinderCompressedIncrement_eq_duhamel_of_split_entrance P M 2 n Q s
    R.configuration u j 0 R.velocity (fun i => R.velocity (i.succ,j))
    (hs.2.2.2.2.1 (.inl j)) (congrFun h₀ (.inl j)) (congrFun h₀ (.inr (0,j)))
    (fun i => by simp) (by
      intro x hx
      obtain ⟨hDeriv,hP,hM,hMass,_,hGrad⟩ := hu x hx
      have hSlot := hasDerivAt_pi.mp hDeriv
      exact ⟨hP,hM,hMass,fun k => hSlot (.inl k),fun k i => hGrad i k,
        fun k => hSlot (.inr (0,k))⟩)
  simpa only [map_zero, zero_add] using he

/-- The maintained frozen-split estimate applies to the actual packed
entrance once the fixed-scale bounds and the slow time rate are supplied. -/
theorem exists_eventually_reopenedReduced_cutoff_low_prices {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {T L B₀ Binit b : ℝ} {C₁ : ℝ≥0∞}
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hB₀ : 0 ≤ B₀) (hBinit : 0 ≤ Binit)
    (hb : 0 < b) (hC₁ : C₁ < ∞) :
    ∃ G CM : ℝ, 0 ≤ G ∧ 0 ≤ CM ∧ ∀ᶠ S : ℝ in atTop,
    ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    let ε := S ^ (-1/2000 : ℝ)
    let μ := weakScale S
    let cap := S ^ (1/100 : ℝ)
    ∀ᶠ n : ℕ in atTop,
    ∀ {r t τ : ℝ}, r ≤ T → ∀ {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux}
      {B W : ℝ≥0∞} {E : CarrierReopenedFourierEntrance c Q t τ v Z a B W}
      (R : CarrierReopenedReducedInputs E) (u : ℝ → CylinderReducedState),
    B ≤ ENNReal.ofReal (L*μ^2) → W ≤ ENNReal.ofReal (Binit*μ) → W ≤ ENNReal.ofReal B₀ →
    (∀ j, CarrierSlowBound Q 1 (E.rate (0,j)) (C₁ * ENNReal.ofReal (μ^2))) →
    P.Fits 2 R.configuration →
    u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (R.velocity k)) →
    (∀ s ∈ Ioo (-r) r,
      HasDerivAt u (cylinderCompressedField P M 2 n Q R.configuration (u s)) s ∧
      (u s).FourierReal ∧ (∀ k, cylinderCut n (u s k) = u s k) ∧
      (∀ (i : Axis) j, u s (.inr (i.succ,j)) = cylinderCut n (R.velocity (i.succ,j)) +
        cylinderCutDerivative Q n i (u s (.inl j))) ∧
      carrierReachedConfigurationHigh ε 5 n (u s) ≤ cap*μ^2 ∧
      (∀ k : ReducedRate, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u s (.inr k)) (l,ξ)) ≤
        ENNReal.ofReal ((2*cap)*μ))) →
    ∀ s ∈ Ioo (-r) r,
    (∀ k θ x, ‖(cylinderCutReadout n 0 θ x (u s (.inr k))).re‖ ≤ G*μ ∧
      ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (u s (.inr k)))).re‖ ≤ G*Q*μ) ∧
      carrierReachedMeanRate n (u s) ≤ CM*(S^b*μ^2) := by
  obtain ⟨G,CM,hG,hCM,h⟩ :=
    exists_eventually_carrierReached_bootstrap_low_prices_of_frozen_split P M (s := 2)
      le_rfl (by decide) hT hBinit hL hB₀ hb hC₁
  refine ⟨G,CM,hG,hCM,?_⟩
  filter_upwards [h] with S hS
  intro Q hSQ hQmax ε μ cap
  filter_upwards [hS Q hSQ hQmax] with n hn
  intro r t τ hr v Z a B W E R u hB hW hW₀ hSlow hP h₀ hFlow
  refine hn hr R.configuration u R.velocity E.rate R.config_real hP
    (fun j => ((modeSourceNorm_order_mono (by decide : 8 ≤ 20) 1 _).trans (R.config_price j)).trans hB)
    R.rate_ae hSlow
    (fun k => ((modeSourceNorm_order_mono (by decide : 1 ≤ 20) 1 _).trans
      (E.rate_bound k 1 (Or.inl rfl))).trans hW) R.spatial_rate ?_ h₀ hFlow
  intro i j
  have he := R.rate_price 1 zero_le_one le_rfl 4 (by decide) (i.succ,j)
  change eLpNorm (cylinderRescaledMode 1 4 (fun l ξ => R.velocity (i.succ,j) (l,ξ)))
    2 phaseFrequencyMeasure ≤ _ at he
  have hWeight : cylinderRescaledMode 1 4 (fun l ξ => R.velocity (i.succ,j) (l,ξ)) =
      cylinderWeightedMode 4 (fun l ξ => R.velocity (i.succ,j) (l,ξ)) := by
    funext p
    obtain ⟨l,ξ⟩ := p
    simp only [cylinderRescaledMode, cylinderWeightedMode, one_pow, one_mul]
  rw [hWeight] at he
  exact he.trans hW₀

end QG.Scalar.Geometry.AuxiliaryPrice
