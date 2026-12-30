import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedPostflightGlobalSlab
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutThirdCap

/-! Uniform ordinary Fourier and coordinate derivative bounds on the actual reopened comparison. -/

noncomputable section
open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Scalar.Geometry.ADM

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private CarrierUncutEvolution.field_development from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierWholeSpacePrices

/-- The same ordinary cutoff caps bound the actual uncut state and its
time derivative. The constants are chosen before the data and the
translated comparison. -/
theorem eventually_reopenedUncut_uniform_weights {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, ∃ H V : ℝ≥0∞, H < ∞ ∧ V < ∞ ∧
      ∀ {B : ℝ}, 0 ≤ B →
      ∀ {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
        {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState},
      let ε := S^(-1/2000 : ℝ)
      let μ := weakScale S
      (∀ j, ‖a j‖ ≤ μ) →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (B*μ^2)) →
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => v₀ k (l,ξ)) ≤ ENNReal.ofReal (B*μ)) →
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) →
      (∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) →
      CarrierUncutComparison S B U u →
      (∀ t ∈ Icc (-ρ) ρ, ∀ b,
        eLpNorm (cylinderWeightedMode 5 (fun l ξ => U.state t b (l,ξ))) 2 phaseFrequencyMeasure ≤ H) ∧
      (∀ t ∈ Icc (-ρ) ρ, ∀ b,
        eLpNorm (cylinderWeightedMode 2 (fun l ξ => U.derivative t b (l,ξ))) 2 phaseFrequencyMeasure ≤ V) := by
  filter_upwards [eventually_carrierReachedCutoff_uniform_limits_of_entrance_reserve P M
    (le_rfl : (1 : ℝ) ≤ 1) hρ] with S hLim
  intro Q
  obtain ⟨H,V,hH,hV,hLim⟩ := hLim Q
  refine ⟨H,V,hH,hV,?_⟩
  intro B hB a v₀ U u ε μ ha haH hvH haR haS hU
  have ha' j : ‖a j‖ ≤ 1*μ := by simpa only [one_mul] using ha j
  obtain ⟨_,_,_,_,hHigh,hVelHigh⟩ := hLim hB a v₀ u ha' haH hvH haR haS
    (hU.reached.mono fun n hn => ⟨hn.1,fun t ht => (hn.2 t ht).1⟩)
  exact ⟨fun t ht b => cylinderWeightedNorm_le_of_tendsto 5
    ((tendstoUniformlyOn_cylinderState_apply hU.state_limit b).tendsto_at ht)
    (hHigh.mono fun n hn => hn t ht b),
    fun t ht b => cylinderWeightedNorm_le_of_tendsto 2
    ((tendstoUniformlyOn_cylinderState_apply hU.derivative_limit b).tendsto_at ht)
    (hVelHigh.mono fun n hn => hn t ht b)⟩

/-- Uniform order-five density and order-two time-rate bounds give one
physical cap on all nonempty words of length at most three. The
reduced equation supplies the words with repeated time directions on
the glued development itself. -/
theorem exists_reopenedWholeSpace_thirdJet_cap (c : Constants) :
    ∃ ε > (0 : ℝ), ∀ (Q ρ : ℝ) {H V : ℝ≥0∞}, H < ∞ → V < ∞ →
      ∃ D ≥ (0 : ℝ),
      ∀ {P : ReducedTaylorData c} {M : ReducedMassTaylor} {S B₀ : ℝ} {E F : ℝ → Development}
        {A : Space3 → ReducedComponent → HarmonicLp 1} {D₀ : Space3 → ReducedRate → CylinderL2}
        (U : ∀ o, CarrierUncutEvolution c P M Q ρ (A o) (D₀ o))
        {u : Space3 → ℕ → ℝ → CylinderReducedState},
      (∀ o, CarrierUncutComparison S B₀ (U o) (u o)) →
      (∀ o j, ModeConjugateSymmetric (sourceDensity 2 (A o j))) →
      (∀ o (i : Axis) j l, (fun ξ => D₀ o (i.succ,j) (l,ξ)) =ᵐ[volume]
        phaseModeDerivative Q i (sourceDensity 2 (A o j)) l) →
      CarrierWholeSpaceSlab c ρ E F →
      (∀ o θ p, p ∈ carrierConeRegion ρ (5 * (1 + ρ) + 1) o →
        (F θ).1 =ᶠ[𝓝 p] ((U o).development θ).1 ∧
        (F θ).2 =ᶠ[𝓝 p] ((U o).development θ).2) →
      (∀ o t, t ∈ Icc (-ρ) ρ → ∀ b,
        eLpNorm (cylinderWeightedMode 5 (fun l ξ => (U o).state t b (l,ξ))) 2 phaseFrequencyMeasure ≤ H) →
      (∀ o t, t ∈ Icc (-ρ) ρ → ∀ b,
        eLpNorm (cylinderWeightedMode 2 (fun l ξ => (U o).derivative t b (l,ξ))) 2 phaseFrequencyMeasure ≤ V) →
      (∀ o t, t ∈ Icc (-ρ) ρ → ∀ θ x, ‖fun j => (U o).configurationField θ j (t,x)‖ < ε) →
      ∀ θ (p : Four), p ∈ carrierSignedSlab ρ →
      ∀ (j : ReducedComponent) (L : List Index), L ≠ [] → L.length ≤ 3 →
        ‖exteriorD4Word L (carrierField (F θ) j) p‖ ≤ D := by
  obtain ⟨ε,hε,hCauchy⟩ := exists_carrierExterior_cauchyWord_bound c 3
  refine ⟨ε,hε,?_⟩
  intro Q ρ H V hH hV
  obtain ⟨D₂,hD₂,hTwo⟩ := exists_carrierDevelopment_firstSecond_cap Q ρ hH hV
  obtain ⟨D₃,_,hThree⟩ := exists_carrierDevelopment_thirdCauchy_cap Q ρ hH
  let A₀ := max (max D₂ D₃) ε
  have hA₀ : 0 ≤ A₀ := hD₂.trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨D,hD,hBound⟩ := hCauchy A₀ hA₀
  refine ⟨D,hD,?_⟩
  intro P M S B₀ E F A D₀ U u hCompare hReal hSpatial hF hGerms hState hTime hConfig θ p hp j L _ hL
  have hCap (q : Four) (hq : q ∈ carrierSignedSlab ρ) : ‖fun k => carrierField (F θ) k q‖ < ε := by
    obtain ⟨hg,hφ⟩ := hGerms q.2 θ q (carrierConeRegion_own_centre hq)
    have hValue : (fun k => carrierField (F θ) k q) = fun k => (U q.2).configurationField θ k q := by
      funext k
      rw [← CarrierUncutEvolution.field_development]
      exact (carrierField_readout_eq_of_development_germs hg hφ k).1
    rw [hValue]
    exact hConfig q.2 q.1 (Ioo_subset_Icc_self hq.1) θ q.2
  have hSym (q : Four) (hq : q ∈ carrierSignedSlab ρ) : ((F θ).1 q).IsSymm := by
    obtain ⟨hPos,_,hAssemble,_,_⟩ := hF.adm θ q hq
    exact hAssemble.symm ▸ assemble_symm _ _ _ (Matrix.isHermitian_iff_isSymm.mp hPos.1)
  obtain ⟨hg,hφ⟩ := hGerms p.2 θ p (carrierConeRegion_own_centre hp)
  have hWords (k : ReducedComponent) (W : List Index) (hW : W.length ≤ 3)
      (hWTime : W.count 0 ≤ 1) : ‖exteriorD4Word W (carrierField (F θ) k) p‖ ≤ A₀ * 1 := by
    rw [mul_one]
    by_cases hNil : W = []
    · subst W
      exact ((norm_le_pi_norm (fun k => carrierField (F θ) k p) k).trans
        (hCap p hp).le).trans (le_max_right _ _)
    have hField : carrierField (F θ) k =ᶠ[𝓝 p] carrierField ((U p.2).development θ) k := by
      cases k with
      | inl ij => exact hg.fun_comp (fun g => g ij.1 ij.2 - flat4 ij.1 ij.2)
      | inr u => exact hφ
    rw [(exteriorD4Word_eventuallyEq hField W).eq_of_nhds]
    by_cases hLen : W.length ≤ 2
    · exact (hTwo (hCompare p.2) (hSpatial p.2) (hState p.2) (hTime p.2) θ p hp.1 k W hNil hLen).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hThree (hCompare p.2) (hReal p.2) (hSpatial p.2) (hState p.2) θ p hp.1 k W
        (by omega) hWTime).trans ((le_max_right _ _).trans (le_max_left _ _))
  simpa only [mul_one] using
    hBound (isOpen_carrierSignedSlab ρ) hp zero_le_one le_rfl
      (hF.metric_three θ) (hF.scalar_three θ) hSym (hF.harmonic θ) (hF.reduced θ) hCap hWords j L hL

end QG.Scalar.Geometry.AuxiliaryPrice
