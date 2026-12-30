import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowClosure
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierLocalizedUncut

/-! The low-closed ordinary order-44 estimate on a prescribed localized comparison. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private massTaylor_readout_mem_eball_of_fits from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedContinuationChart

/-- The price of the increment and the full first jet in ordinary cylindrical order 44,
with phase counting measure and spatial frequency Lebesgue measure. -/
structure CarrierOrdinaryFortyFour (S η : ℝ) (D : Set ℝ) (v : ℝ → CylinderReducedState) : Prop where
  increment : ∀ t ∈ D, ∀ j : ReducedComponent,
    eLpNorm (cylinderWeightedMode 22 (fun l ξ => v t (.inl j) (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (S^η * weakScale S^2)
  rate : ∀ t ∈ D, ∀ k : ReducedRate,
    eLpNorm (cylinderWeightedMode 22 (fun l ξ => v t (.inr k) (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (2 * S^η * weakScale S)

/-- The selected projected paths retain their open time interval, including
the strict neighborhood of the two closed comparison endpoints. -/
def CarrierLocalizedOpenOrbit {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    (S Q B T : ℝ) (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
    (u : ℕ → ℝ → CylinderReducedState) : Prop :=
  ∀ᶠ n : ℕ in atTop,
    u n 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
    ∀ t ∈ Ioo (-T) T,
      let Z := configurationSources 2 n a (u n t)
      CarrierReachedCutoffAt P M S Q n B a (u n) t ∧
      P.Fits 2 Z ∧ M.Fits 2 Z ∧ ‖cylinderMassSource M 2 Z‖ ≤ 1/2 ∧
      ∀ j (i : Axis), u n t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
        cylinderCutDerivative Q n i (u n t (.inl j))

theorem CarrierLocalizedEntrancePrices.frozen_value_price
    {S Q B : ℝ} (hB : 0 ≤ B) {a : ReducedComponent → HarmonicLp 1}
    {z₀ : ReducedComponent → CylinderL2} {v₀ : ReducedRate → CylinderL2}
    {V : ReducedComponent → ModeDensity} {G : ReducedRate → ModeDensity}
    (h : CarrierLocalizedEntrancePrices S Q B a z₀ v₀ V G)
    (ha : ∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V j l)
    {s : ℕ} (hs : s ≤ 45) (j : ReducedComponent) :
    modeSourceNorm s 1 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (B * weakScale S^2) := by
  rw [modeSourceNorm_congr_ae (ha j), ENNReal.ofReal_mul hB]
  exact (modeSourceNorm_order_mono hs 1 _).trans (h.original j)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 18000000 in
/-- The frozen low closure applies on the exact orbit and limit supplied
by the localized comparison. The exact gradient leaves zero entrance tail. -/
theorem eventually_carrierLocalized_fortyFour
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    {B ρ T η : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ) (hρT : ρ < T) (hη : 0 < η) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∀ {a : ReducedComponent → HarmonicLp 1} {z₀ : ReducedComponent → CylinderL2}
      {v₀ : ReducedRate → CylinderL2} {V : ReducedComponent → ModeDensity}
      {G : ReducedRate → ModeDensity} {u : ℕ → ℝ → CylinderReducedState}
      {U : CarrierUncutEvolution c P M Q ρ a v₀},
      (∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V j l) →
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) →
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
      (∀ j, ‖a j‖ ≤ B * weakScale S) →
      (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => V j p.1 p.2) →
      (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun p => G k p.1 p.2) →
      CarrierLocalizedHighEntrance S Q B a z₀ v₀ V G →
      CarrierLocalizedOpenOrbit P M S Q B T a v₀ u →
      CarrierUncutComparison S B U u →
      CarrierOrdinaryFortyFour S η (Icc (-ρ) ρ) U.state := by
  let γ := min (1/2000 : ℝ) (η/88)
  have hγ : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγη : 44*γ < η := by
    have h := min_le_right (1/2000 : ℝ) (η/88)
    change γ ≤ η/88 at h
    linarith
  have hClose := exists_eventually_carrierReached_ordinary_fortyFour_of_newton_split_and_entrance_prices
    P M hγ (min_le_left _ _) hγη hB hB hB
    (C₁ := ENNReal.ofReal B) ENNReal.ofReal_lt_top hρ hρT hB (s := 2) (by decide) (by decide)
  obtain ⟨δ,hδ,hFit⟩ := exists_carrier_closedTaylorChart P M 2
  have hDecay : Tendsto (fun S : ℝ => B * weakScale S) atTop (𝓝 0) := by
    simpa only [mul_zero] using weakScale_tendsto_zero.const_mul B
  filter_upwards [hClose,hDecay.eventually_le_const hδ,eventually_ge_atTop (1 : ℝ),
    weakScale_tendsto_zero.eventually_le_const zero_lt_one]
    with S hClose hSmall hS hμ₁
  intro Q hSQ hQ a z₀ v₀ V G u U ha haR haS haN hz hv hEntry hOpen hCompare
  let μ := weakScale S
  let ε := S^(-γ)
  have hμ := weakScale_nonneg hS
  have hε : 0 < ε := Real.rpow_pos_of_pos (zero_lt_one.trans_le hS) _
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS (neg_nonpos.mpr hγ.le)
  have hNorm : ‖a‖ ≤ B*μ := (pi_norm_le_iff_of_nonneg (mul_nonneg hB hμ)).mpr haN
  obtain ⟨hP,hM⟩ := hFit a (hNorm.trans hSmall)
  have hFixed (j : ReducedComponent) :=
    hEntry.toCarrierLocalizedEntrancePrices.frozen_value_price hB ha (by decide : 44 ≤ 45) j
  have hMoment (j : ReducedComponent) : modeSourceNorm 1 1 (sourceDensity 2 (a j)) < ∞ :=
    ((modeSourceNorm_order_mono (by decide : 1 ≤ 44) 1 _).trans (hFixed j)).trans_lt ENNReal.ofReal_lt_top
  have hμsq : μ^2 ≤ μ := by
    rw [pow_two]
    exact mul_le_of_le_one_left hμ hμ₁
  have hLift (i : Axis) (k : Bool × ReducedComponent) :
      modeSourceNorm 44 1 (liftedCoefficientInputs 2 Q i a k) ≤ ENNReal.ofReal (B * μ) := by
    obtain ⟨b,j⟩ := k
    cases b
    · simp only [liftedCoefficientInputs, Bool.false_eq_true, ↓reduceIte]
      exact (hFixed j).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hμsq hB))
    · simp only [liftedCoefficientInputs, ↓reduceIte]
      have he (l : ℤ) : phaseModeDerivative Q i (sourceDensity 2 (a j)) l =ᵐ[volume] G (i.succ,j) l :=
        (hEntry.gradient i j l).symm.trans (cylinder_ae_section (hv (i.succ,j)) l)
      rw [modeSourceNorm_congr_ae he]
      exact (modeSourceNorm_order_mono (by decide : 44 ≤ 45) 1 _).trans (hEntry.rate_high _ 1 (Or.inl rfl))
  obtain ⟨hInc,hRate⟩ := hClose Q hSQ hQ a u U.state z₀ v₀ (fun _ _ => 0) V (fun j => G (0,j))
    haR hMoment hP hM hFixed
    (fun θ x => ⟨reducedTaylor_readout_mem_eball_of_fits P 2 a hP 0 θ x,
      massTaylor_readout_mem_eball_of_fits M 2 a hM 0 θ x⟩)
    hLift hEntry.gradient hEntry.gradient_high hEntry.measurable_value (fun j => hEntry.measurable_rate (0,j))
    hz (fun j => hv (0,j)) hEntry.value_high hEntry.slow_two (fun j => hEntry.rate (0,j)) hEntry.slow
    hCompare.state_limit (hOpen.mono fun n hn => by
      obtain ⟨h₀,hOrbit⟩ := hn
      refine ⟨h₀,?_,?_,?_,?_,?_,?_⟩
      · intro j i
        rw [hEntry.cutoff_gradient, map_zero, add_zero]
      · intro i j
        rw [← enorm_cylinderCutRescaledWeight_eq_projected, map_zero, enorm_zero]
        exact zero_le
      · intro k
        change carrierRescaledNorm ε 22 (fun l ξ => cylinderCut n (u n 0 (.inr k)) (l,ξ)) ≤ _
        rw [h₀]
        change carrierRescaledNorm ε 22 (fun l ξ => cylinderCut n (cylinderCut n (v₀ k)) (l,ξ)) ≤ _
        rw [cylinderCut_idem]
        exact (carrierRescaledNorm_projectedEntranceMode_le hε hε₁ (by decide : 2*22 ≤ 45) n (v₀ k)
          (hEntry.measurable_rate k) (hv k)).trans (hEntry.rate_high k 2 (Or.inr rfl))
      · exact fun t ht => (hOrbit t ht).1.flow
      · intro t ht
        obtain ⟨h, hP, hM, hMass, _⟩ := hOrbit t ht
        exact ⟨h.real, hP, hM,
          (fun θ x => reducedTaylor_readout_mem_eball_of_fits P 2 _ hP Q θ x),
          reachedConfigurationReadout_mem_mass_eball M 2 n a (u n t) hM Q,
          hMass.trans_lt (by norm_num), h.timeRows,
          reachedConfigurationReadout_reducedInverse_symm 2 n a (u n t) haS h.symmetric Q⟩
      · exact fun t ht => ⟨(hOrbit t ht).1.support, (hOrbit t ht).2.2.2.2⟩)
  exact ⟨hInc,hRate⟩

end QG.Scalar.Geometry.AuxiliaryPrice
