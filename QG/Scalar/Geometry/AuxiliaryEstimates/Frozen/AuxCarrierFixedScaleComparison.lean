import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleComparisonFourier
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleEntrancePrice
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleSigned

/-! All-order persistence of the original localized cutoff comparison.
One low chart is chosen before any derivative order or localization centre. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology
namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 6500000
set_option maxRecDepth 5500

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

theorem eventually_carrierUncutComparison_allOrder_rates {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ S : ℝ in atTop, ∀ {Q ρ : ℝ}, S ≤ Q → 0 < ρ →
      ∀ {a : ReducedComponent → HarmonicLp 1}
        {v₀ : ReducedRate → CylinderL2} {U : CarrierUncutEvolution c P M Q ρ a v₀}
        {u : ℕ → ℝ → CylinderReducedState},
    CarrierUncutComparison S B U u →
    (∀ j, ‖a j‖ ≤ B*weakScale S) →
    (∀ j, carrierRescaledNorm (S ^ (-1/2000 : ℝ)) 5 (sourceDensity 2 (a j)) ≤
      ENNReal.ofReal (B*weakScale S^2)) →
    (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) →
    (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
    ∀ {z₀ : ReducedComponent → CylinderL2} {V : ReducedComponent → ModeDensity}
      {G : ReducedRate → ModeDensity},
    CarrierLocalizedEntrancePrices S Q B a z₀ v₀ V G →
    ∀ m : ℕ, ∃ H : ℝ≥0∞, H < ∞ ∧ ∀ t ∈ Icc (-ρ) ρ, ∀ k : ReducedRate,
      eLpNorm (cylinderWeightedMode m (fun l ξ => U.state t (.inr k) (l,ξ))) 2 phaseFrequencyMeasure ≤ H := by
  classical
  obtain ⟨δs,hδs,hSolve⟩ := exists_carrierFixedScale_signed_rate_price P M 2 (by decide)
  obtain ⟨δl,hδl,hLow⟩ := exists_carrierFixedScale_low_fourier_of_comparison P M
  obtain ⟨δm,hδm,hMass⟩ := exists_norm_cylinderUndividedRows_le_near_flat P M 2 (η := 1/4) (by norm_num)
  obtain ⟨δp,J,hδp,hJ,hPhys⟩ := exists_reached_cylinderUndividedCoefficient_physical_prices c
  let δ := min δs (min δl δm)
  have hδ : 0 < δ := lt_min hδs (lt_min hδl hδm)
  have hFit := eventually_carrierConfigurationSources_projected_orderTen_fits P M (s := 2)
    (by decide) (le_max_left (1 : ℝ) B) hδ
  filter_upwards [hFit,eventually_carrierReachedConfigurationReadout_orderTen_le,
    weakScale_tendsto_zero.eventually_lt_const hδp,eventually_ge_atTop (1 : ℝ)] with
      S hFit hRead hη hS
  intro Q ρ hSQ hρ a v₀ U u hComp ha haH haReal haSym z₀ V G hEntry m
  have hMoment (j : ReducedComponent) : modeSourceNorm 1 1 (sourceDensity 2 (a j)) < ∞ :=
    (modeSourceNorm_order_mono (by decide : 1 ≤ 2) 1 _).trans_lt
      ((modeSourceNorm_sourceDensity 2 (a j)).trans_lt enorm_lt_top)
  have hVal := hEntry.configuration_high
  have hRate := hEntry.cylinder_high
  let r := max 1 m
  let I := Icc (-ρ) ρ
  let Z n t := configurationSources 2 n a (u n t)
  let z n t θ x := reachedConfigurationReadout 2 n Q θ x a (u n t)
  let C n t := cylinderUndividedCoefficient P M 2 (Z n t)
  have hQ : 1 ≤ Q := hS.trans hSQ
  have hμ : 0 ≤ weakScale S := weakScale_nonneg hS
  obtain ⟨H₀,V₀,hH₀,hV₀,hA,hV⟩ := exists_carrierFixedScale_entrance_bounds 2 r a v₀
    (fun j => hVal j r) (fun k => hRate k r)
  obtain ⟨L,hL,hLow⟩ := hLow hComp fun j => by
    rw [carrierRescaledNorm_one_eq_weighted]
    exact (hVal j 3).eLpNorm_lt_top
  obtain ⟨F,hF,hTail⟩ := exists_carrierFixedScale_entrance_gradient_defect_price Q a v₀ hEntry.gradient (fun k => hRate k 2)
  let D := |auxFourierNormalization| * L
  let Lₜ := J * (D + F)
  have hD : 0 ≤ D := mul_nonneg (abs_nonneg _) hL
  have hLₜ : 0 ≤ Lₜ := mul_nonneg hJ (add_nonneg hD hF)
  have hRows : ∀ᶠ n in atTop,
      (u n 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (v₀ k))) ∧
      ∀ t ∈ I, CarrierReachedCutoffAt P M S Q n B a (u n) t ∧
        (∀ j (i : Axis), u n t (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
          cylinderCutDerivative Q n i (u n t (.inl j))) ∧
        (‖Z n t‖ < δ ∧ P.Fits 2 (Z n t) ∧ M.Fits 2 (Z n t) ∧ ‖cylinderMassSource M 2 (Z n t)‖ ≤ 1/4) ∧
        (∀ θ x, ‖z n t θ x‖ < δp) ∧
        (∀ k : ReducedRate, eLpNorm (carrierRootMode 1 1 (u n t (.inr k))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) ∧
        (∀ k, ‖C n t k‖ₑ ≤ ENNReal.ofReal L) ∧
        (∀ k, eLpNorm (carrierRootMode 1 1 (C n t k)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) ∧
        (∀ k : ReducedRate, eLpNorm (cylinderCompressedField P M 2 n Q a (u n t) (.inr k)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) := by
    filter_upwards [hComp.reached,hLow] with n hn hLn
    refine ⟨hn.1,?_⟩
    intro t ht
    obtain ⟨hRt,hGt⟩ := hn.2 t ht
    have hCap := (le_add_of_nonneg_left (mul_nonneg hB (sq_nonneg (weakScale S)))).trans hRt.configurationCap
    obtain ⟨hZ,hP,hM,_⟩ := hFit n a (u n t) (fun j => (ha j).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ)) hCap
    have hSmall := (hMass (Z n t) (hZ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).1
    have hz θ x := (hRead 2 n Q a (u n t) (fun j =>
      (carrierReachedConfigurationHigh_bounds_source _ 5 2 n a (u n t) (fun j => hRt.support (.inl j))
        (mul_nonneg hB (sq_nonneg (weakScale S))) haH j).trans
        (ENNReal.ofReal_le_ofReal hRt.configurationCap)) θ x).trans_lt hη
    exact ⟨hRt,hGt,⟨hZ,hP,hM,hSmall⟩,hz,
      hLn t ht (hZ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩
  obtain ⟨H,hH,hRateH⟩ := hSolve r (by dsimp [r]; omega) Q hQ L Lₜ H₀ V₀ hL hLₜ hH₀ hV₀
    a u U.state ρ hρ haReal hA hComp.state_limit (hRows.mono fun n hn => by
      refine ⟨fun j => congrFun hn.1 (.inl j),fun k => ?_,?_⟩
      · rw [hn.1, Sum.elim_inr, cylinderCut_idem]
        exact hV n k
      · intro t ht
        obtain ⟨hRt,_,⟨hZ,hP,hM,hMass⟩,_,hLow,hNorm,hWeighted,hVel⟩ := hn.2 t ht
        refine ⟨hRt.flow,hRt.real,hP,hM,
          fun θ x k => reducedTaylor_readout_mem_eball_of_fits P 2 (Z n t) hP Q θ x k,
          reachedConfigurationReadout_mem_mass_eball M 2 n a (u n t) hM Q,
          hMass,hRt.timeRows,reachedConfigurationReadout_reducedInverse_symm 2 n a (u n t) haSym hRt.symmetric Q,
          hRt.support,hZ.trans_le (min_le_left _ _),hLow,hNorm,hWeighted,?_,hVel⟩
        exact carrierRescaledNorm_configurationSources_finite_of_entrance 2 (2*r+6) n a (u n t)
          (fun j => hRt.support (.inl j)) (fun j => by rw [carrierRescaledNorm_one_eq_weighted]; exact
            (hVal j (2*r+6)).eLpNorm_lt_top)) (hRows.mono fun n hn => by
      intro t ht
      obtain ⟨hRt,hGt,_,hNear,hLow,_,_,_⟩ := hn.2 t (Ioo_subset_Icc_self ht)
      have hChart : ∀ᶠ τ in 𝓝 t, (u n τ).FourierReal ∧ P.Fits 2 (Z n τ) ∧ M.Fits 2 (Z n τ) ∧
          (∀ θ x k, z n τ θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
          (∀ θ x, z n τ θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
        obtain ⟨hr,_,⟨_,hp,hm,_⟩,_⟩ := hn.2 τ (Ioo_subset_Icc_self hτ)
        exact ⟨hr.real,hp,hm,
          fun θ x k => reducedTaylor_readout_mem_eball_of_fits P 2 (Z n τ) hp Q θ x k,
          reachedConfigurationReadout_mem_mass_eball M 2 n a (u n τ) hm Q⟩
      have hRateOne (k : ReducedRate) : eLpNorm (u n t (.inr k)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L := by
        have he : carrierRootMode 1 0 (u n t (.inr k)) = ⇑(u n t (.inr k)) := by
          funext p
          simp only [carrierRootMode,pow_zero,Complex.ofReal_one,one_mul]
        rw [← he]
        exact (eLpNorm_carrierRootMode_mono_order 1 (by decide : 0 ≤ 1)
          (Lp.stronglyMeasurable (u n t (.inr k))).measurable 1).trans (hLow k)
      obtain ⟨hTime,hSpace⟩ := hPhys P M 2 n Q a (u n) t (fun i j => v₀ (i.succ,j)) D
        (fun _ => D) (fun _ => F) hNear haReal hMoment
        (fun j => hasDerivAt_pi.mp hRt.flow (.inl j)) (fun i j => hGt j i) hChart
        (fun j θ x => norm_cylinderCutReadout_re_le_of_one Q θ x n (u n t (.inr (0,j))) hL (hRateOne (0,j)))
        (fun i j θ x => norm_cylinderCutReadout_re_le_of_one Q θ x n (u n t (.inr (i.succ,j))) hL (hRateOne (i.succ,j)))
        (hTail n)
      refine ⟨?_,fun i k θ x => hSpace i (some (.inl (i,k))) θ x⟩
      intro k θ x
      obtain ⟨d,hd,hBound⟩ := hTime k θ x
      exact ⟨d,hd,hBound.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hF) hJ)⟩)
  refine ⟨H,hH,fun t ht k => ?_⟩
  rw [← carrierRootMode_one_even]
  have h := eLpNorm_carrierRootMode_mono_order 1 (Nat.mul_le_mul_left 2 (le_max_right 1 m))
    (Lp.stronglyMeasurable (U.state t (.inr k))).measurable 2
  rw [carrierRootMode_one_even r] at h
  exact h.trans (hRateH t ht k)

/-- The original localized entrance and its selected uncut limit carry
all ordinary cylindrical rate orders on the same closed first-flight interval. -/
theorem eventually_exists_carrierLocalized_uncut_comparison_allOrder_rates_uniform (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B ρ T : ℝ} (hB : 0 ≤ B)
    (hρ : 0 < ρ) (hρT : ρ < T) {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ B₀ A : ℝ, 0 ≤ B₀ ∧ 0 ≤ A ∧ ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∃ H L : ℝ≥0∞, H < ∞ ∧ L < ∞ ∧
    ∀ d : CarrierData, CarrierInput S Q B d →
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
      ∃ (z₀ : ReducedComponent → CylinderL2) (u : ℕ → ℝ → CylinderReducedState),
        (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun q => V j q.1 q.2) ∧
        CarrierLocalizedEntrancePrices S Q B₀ a z₀ v₀ V G ∧
        (∀ j, ‖a j‖ ≤ B₀ * weakScale S) ∧
        (∀ j, carrierRescaledNorm (S ^ (-1/2000 : ℝ)) 5 (sourceDensity 2 (a j)) ≤
          ENNReal.ofReal (B₀ * (weakScale S)^2)) ∧
        (∀ k, carrierRescaledNorm (S ^ (-1/2000 : ℝ)) 5 (fun l ξ => v₀ k (l,ξ)) ≤
          ENNReal.ofReal (B₀ * weakScale S)) ∧
        CarrierUncutComparison S B₀ U u ∧
        (∀ t ∈ Icc (-ρ) ρ, ∀ b,
          eLpNorm (cylinderWeightedMode 5 (fun l k => U.state t b (l,k))) 2 phaseFrequencyMeasure ≤ H) ∧
        (∀ t ∈ Icc (-ρ) ρ, ∀ b,
          eLpNorm (cylinderWeightedMode 2 (fun l k => U.derivative t b (l,k))) 2 phaseFrequencyMeasure ≤ L) ∧
        (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) ∧
        ∀ m : ℕ, ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ t ∈ Icc (-ρ) ρ, ∀ k : ReducedRate,
          eLpNorm (cylinderWeightedMode m (fun l ξ => U.state t (.inr k) (l,ξ)))
            2 phaseFrequencyMeasure ≤ K := by
  obtain ⟨B₀,A,hB₀,hA,hComparison⟩ :=
    eventually_exists_carrierLocalized_uncut_comparison_uniform c P M hB hρ hρT hIn hOut
  refine ⟨B₀,A,hB₀,hA,?_⟩
  filter_upwards [hComparison,eventually_carrierUncutComparison_allOrder_rates P M hB₀]
    with S hComparison hAllOrders
  intro Q hSQ hQmax
  obtain ⟨H,L,hH,hL,hData⟩ := hComparison Q hSQ hQmax
  refine ⟨H,L,hH,hL,?_⟩
  intro d hd
  obtain ⟨a₀,E,hAux,hGraph,hLocal⟩ := hData d hd
  refine ⟨a₀,E,hAux,hGraph,?_⟩
  intro p β hβIn hβOut
  obtain ⟨V,G,a,v₀,U,ha,haR,hv₀,hTrace,z₀,u,hz₀,hEntry,haN,haH,hvH,hu,hHigh,hTime,haS⟩ :=
    hLocal p β hβIn hβOut
  exact ⟨V,G,a,v₀,U,ha,haR,hv₀,hTrace,z₀,u,hz₀,hEntry,haN,haH,hvH,hu,hHigh,hTime,haS,
    hAllOrders hSQ hρ hu haN haH haR haS hEntry⟩

end QG.Scalar.Geometry.AuxiliaryPrice
