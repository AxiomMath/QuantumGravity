import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedBootstrapPhysicalPricesFixedChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedCutoffComparison
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutReadoutPrices

/-! Physical prices for any uniform limit of the reached cutoff orbit,
including both endpoints of the comparison interval. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private reachedConfigurationReadout_add from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedConfigurationReadout

set_option maxRecDepth 6500 in
set_option maxHeartbeats 12000000 in
/-- The physical prices pass to the given limit of the same actual
cutoff family. The entrance bounds and fixed-scale continuation caps
supply the low estimates, with an arbitrary positive loss in the
configuration and rate-mean estimates. -/
theorem exists_eventually_uncut_physical_prices_of_reached_uniform {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {ρ B₀ : ℝ} (hρ : 0 < ρ) (hB₀ : 0 ≤ B₀)
    {C₀ C₁ : ℝ≥0∞} (hC₀ : C₀ < ∞) (hC₁ : C₁ < ∞) {η : ℝ} (hη : 0 < η) :
    ∃ Gmax CM CZ : ℝ, 0 ≤ Gmax ∧ 0 ≤ CM ∧ 0 ≤ CZ ∧
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    let D := Icc (-ρ) ρ
    let μ := weakScale S
    let ε := S^(-1/2000 : ℝ)
    ∀ (a : ReducedComponent → HarmonicLp 1)
      (z₀ : ReducedComponent → CylinderL2) (v₀ : ReducedRate → CylinderL2)
      (A : ReducedComponent → ModeDensity) (V : ReducedRate → ModeDensity)
      (u : ℕ → ℝ → CylinderReducedState) (U : ℝ → CylinderReducedState),
    (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) →
    (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => sourceDensity 2 (a j) p.1 p.2) →
    (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => A j p.1 p.2) →
    (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun p => V k p.1 p.2) →
    (∀ j, ‖a j‖ ≤ B₀*μ) →
    (∀ j, carrierRescaledNorm ε 5 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (B₀*μ^2)) →
    (∀ j, modeSourceNorm 45 1 (A j) ≤ C₀ * ENNReal.ofReal (μ^2)) →
    (∀ j, CarrierSlowBound Q 1 (V (0,j)) (C₁ * ENNReal.ofReal (μ^2))) →
    (∀ k, modeSourceNorm 1 1 (V k) ≤ ENNReal.ofReal (B₀*μ)) →
    (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l) →
    (∀ (i : Axis) j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => v₀ (i.succ,j) (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal B₀) →
    (∀ n j (i : Axis), cylinderCut n (v₀ (i.succ,j)) =
      cylinderCutDerivative Q n i (cylinderCut n (z₀ j))) →
    (∀ᶠ n : ℕ in atTop, u n 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k)) ∧
      ∀ t ∈ D, CarrierReachedCutoffAt P M S Q n B₀ a (u n) t ∧
      (∀ j (i : Axis), u n t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
        cylinderCutDerivative Q n i (u n t (.inl j)))) →
    TendstoUniformlyOn u U atTop D →
    ∃ g : ℝ → ReducedRate → CylinderL2,
      (∀ t ∈ D, ∀ k, ⇑(g t k) =ᵐ[phaseFrequencyMeasure]
        cylinderDerivativeDensity Q 2 (⇑(U t (.inr k)))) ∧
      ∀ t ∈ D,
        (∀ θ x, ‖uncutConfigurationReadout 2 Q θ x a (U t)‖ ≤ CZ*(S^η*μ^2)) ∧
        (∀ k θ x, ‖(evalMode 0 (fun l ξ => U t (.inr k) (l,ξ)) θ x).re‖ ≤ Gmax*μ ∧
          ‖(evalMode 0 (fun l ξ => g t k (l,ξ)) θ x).re‖ ≤ Gmax*Q*μ) ∧
        ∀ k x, |carrierPhaseMean (2*Real.pi)
          (fun θ => (evalMode 0 (fun l ξ => U t (.inr k) (l,ξ)) θ x).re)| ≤ CM*(S^η*μ^2) := by
  obtain ⟨Gmax,CM,CZ,δF,hGmax,hCM,hCZ,hδF,hPhysical⟩ :=
    exists_eventually_carrierReached_bootstrap_physical_prices_fixed_chart P M
      (by decide : 2 ≤ 2) hη hρ.le hB₀ hB₀ hC₀ hC₁
  let δ := min 1 δF
  have hδ : 0 < δ := lt_min (by norm_num) hδF
  have hδtop : δ < ∞ := (min_le_left _ _).trans_lt (by norm_num)
  have hδreal := ENNReal.toReal_pos hδ.ne' hδtop.ne
  have hFit := eventually_carrierConfigurationSources_projected_orderTen_fits P M
    (by decide : 2 ≤ 3) (le_max_left (1 : ℝ) B₀) hδreal
  refine ⟨Gmax,CM,CZ,hGmax,hCM,hCZ,?_⟩
  filter_upwards [hFit,hPhysical,eventually_ge_atTop (1 : ℝ)] with S hFit hPhysical hS
  intro Q hSQ hQmax D μ ε a z₀ v₀ A V u U ha hzA hz₀ hv₀ haN haHigh hA hV hInitV
    hMatch hEntry hComp₀ hPath hU
  let cap := S^(1/100 : ℝ)
  have hSpos := zero_lt_one.trans_le hS
  have hμ : 0 ≤ μ := weakScale_nonneg hS
  have hε : 0 < ε := Real.rpow_pos_of_pos hSpos _
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS (by norm_num)
  have hcap : 0 ≤ cap := Real.rpow_nonneg hSpos.le _
  have hD : closure (Ioo (-ρ) ρ) = D := closure_Ioo (by linarith only [hρ])
  have hPathHigh : ∀ᶠ n : ℕ in atTop, ∀ t ∈ D, ∀ b,
      carrierRescaledNorm ε 5 (fun l ξ => u n t b (l,ξ)) ≤
        ENNReal.ofReal (cap*μ^2 + (2*cap)*μ) := by
    filter_upwards [hPath] with n hn t ht b
    have hr := (hn.2 t ht).1
    rcases b with j | k
    · have h := carrierReachedConfigurationHigh_bounds ε 5 n (u n t) j
      rw [hr.support (.inl j)] at h
      exact h.trans (ENNReal.ofReal_le_ofReal
        (((le_add_of_nonneg_left (mul_nonneg hB₀ (sq_nonneg μ))).trans hr.configurationCap).trans
          (le_add_of_nonneg_right (by positivity))))
    · have h := enorm_carrierSymmetricEnergySq_controls_rate ε 5 n
        (cylinderUndividedTimeTail P M 2 (configurationSources 2 n a (u n t)))
        (fun k => u n t (.inr k)) hr.timeRows k
      rw [hr.support (.inr k)] at h
      exact h.trans (ENNReal.ofReal_le_ofReal
        ((show 2 * _ ≤ (2*cap)*μ by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr.rateCap (by norm_num)).trans
          (le_add_of_nonneg_left (by positivity))))
  let H := ENNReal.ofReal ((ε^10)⁻¹) * ENNReal.ofReal (cap*μ^2 + (2*cap)*μ)
  have hH : H < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hOrdinary : ∀ᶠ n : ℕ in atTop, ∀ t ∈ D, ∀ b,
      eLpNorm (cylinderWeightedMode 5 (fun l ξ => u n t b (l,ξ))) 2 phaseFrequencyMeasure ≤ H := by
    filter_upwards [hPathHigh] with n hn t ht b
    have hMeas (l : ℤ) : Measurable (fun ξ => u n t b (l,ξ)) :=
      (Lp.stronglyMeasurable (u n t b)).measurable.comp (measurable_const.prodMk measurable_id)
    exact (eLpNorm_cylinderWeightedMode_le_rescaled hε hε₁ 5 2 hMeas).trans
      (mul_le_mul' le_rfl (hn t ht b))
  have hPrices : ∀ᶠ n : ℕ in atTop, ∀ t ∈ D,
      (∀ θ x, ‖reachedConfigurationReadout 2 n Q θ x a (u n t)‖ ≤ CZ*(S^η*μ^2)) ∧
      (∀ k θ x, ‖(cylinderCutReadout n 0 θ x (u n t (.inr k))).re‖ ≤ Gmax*μ ∧
        ‖(cylinderCutReadout n 0 θ x (cylinderCutDerivative Q n 2 (u n t (.inr k)))).re‖ ≤ Gmax*Q*μ) ∧
      carrierReachedMeanRate n (u n t) ≤ CM*(S^η*μ^2) := by
    filter_upwards [hPath,hPhysical Q hSQ hQmax] with n hn hnp
    have hPrice := hnp (le_rfl (a := ρ)) a (u n) z₀ v₀ A V ha hzA hz₀ hv₀ hA hV hInitV
      hMatch hEntry (hComp₀ n) hn.1 (by
        intro t ht
        obtain ⟨hr,hComp⟩ := hn.2 t (Ioo_subset_Icc_self ht)
        have hSmall := hFit n a (u n t) (fun j => (haN j).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ))
          ((le_add_of_nonneg_left (mul_nonneg hB₀ (sq_nonneg μ))).trans hr.configurationCap)
        have hF : ‖configurationSources 2 n a (u n t)‖ₑ < δF := by
          have h := (ENNReal.ofReal_lt_ofReal_iff hδreal).mpr hSmall.1
          rw [ENNReal.ofReal_toReal hδtop.ne, ofReal_norm] at h
          exact h.trans_le (min_le_right _ _)
        refine ⟨hr.flow,hr.real,hSmall.2.1,hSmall.2.2.1,hSmall.2.2.2.le,hr.support,hComp,hF,
          fun j => ?_,fun k => ?_⟩
        · exact (carrierReachedConfigurationHigh_bounds_source ε 5 2 n a (u n t)
            (fun j => hr.support (.inl j)) (mul_nonneg hB₀ (sq_nonneg μ)) haHigh j).trans
            (ENNReal.ofReal_le_ofReal hr.configurationCap)
        · refine (enorm_carrierSymmetricEnergySq_controls_rate ε 5 n
            (cylinderUndividedTimeTail P M 2 (configurationSources 2 n a (u n t)))
            (fun k => u n t (.inr k)) hr.timeRows k).trans (ENNReal.ofReal_le_ofReal ?_)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hr.rateCap (by norm_num))
    have hu : ContinuousOn (u n) D := fun t ht =>
      (hn.2 t ht).1.flow.continuousAt.continuousWithinAt
    have hSlot (b : ReducedState) : ContinuousOn (fun t => u n t b) D :=
      (continuous_apply b).comp_continuousOn hu
    have hConfig θ x : ContinuousOn (fun t => reachedConfigurationReadout 2 n Q θ x a (u n t)) D := by
      rw [continuousOn_pi]
      intro j
      simp only [reachedConfigurationReadout_add]
      exact continuousOn_const.add (Complex.continuous_re.comp_continuousOn
        ((cylinderCutReadout n Q θ x).continuous.comp_continuousOn (hSlot (.inl j))))
    have hExtend {f : ℝ → ℝ} {m : ℝ} (hf : ContinuousOn f D)
        (h : ∀ t ∈ Ioo (-ρ) ρ, f t ≤ m) : ∀ t ∈ D, f t ≤ m := by
      rw [← hD] at hf ⊢
      exact fun t ht => le_on_closure h hf continuousOn_const ht
    intro t ht
    refine ⟨fun θ x => hExtend (hConfig θ x).norm (fun τ hτ => (hPrice τ hτ).2.2.1 Q θ x) t ht,
      fun k θ x => ⟨?_,?_⟩, hExtend ((continuous_carrierReachedMeanRate n).comp_continuousOn hu)
        (fun τ hτ => (hPrice τ hτ).2.1) t ht⟩
    · exact hExtend (Complex.continuous_re.comp_continuousOn
        ((cylinderCutReadout n 0 θ x).continuous.comp_continuousOn (hSlot (.inr k)))).norm
        (fun τ hτ => ((hPrice τ hτ).1 k θ x).1) t ht
    · exact hExtend (Complex.continuous_re.comp_continuousOn
        ((cylinderCutReadout n 0 θ x).continuous.comp_continuousOn
          ((cylinderCutDerivative Q n 2).continuous.comp_continuousOn (hSlot (.inr k))))).norm
        (fun τ hτ => ((hPrice τ hτ).1 k θ x).2) t ht
  exact exists_uncutPhysicalReadout_prices_of_uniform hU 2 Q a hH hOrdinary
    (hPath.mono fun _ hn t ht => (hn.2 t ht).1.support) (by positivity) hPrices

end QG.Scalar.Geometry.AuxiliaryPrice
