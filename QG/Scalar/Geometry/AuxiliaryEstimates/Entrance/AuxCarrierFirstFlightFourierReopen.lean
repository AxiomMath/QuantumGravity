import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstWaitInstalledFlight
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierSelectedOfferFourierEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferPhysicalReopen
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedAngularExact
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierSelectedOfferConfiguration

/-! Reinitialize the exact smooth first-flight witness at its physical offer. -/

noncomputable section
open Filter Matrix Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private tendsto_weakScale_power from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass
open private d4_translate from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalDates
open private CarrierUncutEvolution.field_development from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierWholeSpacePrices

private theorem carrierAtPhysicalDates_eq_canonical (G : Development) :
    carrierAtPhysicalDates G = carrierCanonicalDevelopment G := by
  have h (q : Four) : q + (1,0) = (q.1 + 1,q.2) := by
    rcases q with ⟨t,x⟩
    change (t+1,x+0) = (t+1,x)
    rw [add_zero]
  apply Prod.ext <;> funext q <;>
    simp only [carrierAtPhysicalDates, carrierCanonicalDevelopment, h]

private theorem sharp_old_offer_data
    {c : Constants} {Q S ρ Gmax CM CZ η r : ℝ}
    {d : CarrierData} {a₀ : ℝ → Aux} {E : CarrierEntranceSlice c Q d a₀}
    {P : ReducedTaylorData c} {M : ReducedMassTaylor} {F : ℝ → Development}
    {t θ : ℝ} {x : Space3}
    (A : CarrierLocalizedUncutPatch E P M ρ S Gmax CM CZ η (5 * (1 + ρ) + 1) x)
    (hSlab : CarrierWholeSpaceSlab c ρ E.development F)
    (hTime : t+1 ∈ Ioo (-ρ) ρ)
    (hg : (F θ).1 =ᶠ[𝓝 ((t+1,x) : Four)] (A.evolution.development θ).1)
    (hφ : (F θ).2 =ᶠ[𝓝 ((t+1,x) : Four)] (A.evolution.development θ).2)
    (hSmall : CZ * (S ^ η * weakScale S ^ 2) < r) (hS : 1 ≤ S) :
    let Z := carrierCanonicalDevelopment (F θ)
    ‖fun j => carrierField Z j (t,x)‖ < r ∧
      (∀ᶠ p in 𝓝 (t,x), (Z.1 p).IsSymm) ∧
      (∀ j, DifferentiableAt ℝ (carrierField Z j) (t,x)) ∧
      ∀ k : ReducedRate, |d4 (carrierField Z k.2) k.1 (t,x)| ≤ max Gmax 0 * weakScale S := by
  let p : Four := (t+1,x)
  have hp : p ∈ carrierSignedSlab ρ := ⟨hTime,mem_univ _⟩
  have hPoint : ((t,x) : Four) + (1,0) = p := by
    change (t+1,x+0) = (t+1,x)
    rw [add_zero]
  have hNear := (isOpen_carrierSignedSlab ρ).mem_nhds hp
  let Z := carrierCanonicalDevelopment (F θ)
  have hTranslated (j : ReducedComponent) :
      carrierField Z j = fun q => carrierField (F θ) j (q+(1,0)) := by
    dsimp only [Z]
    rw [← carrierAtPhysicalDates_eq_canonical]
    cases j <;> rfl
  change ‖fun j => carrierField Z j (t,x)‖ < r ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · have hRead : (fun j => carrierField Z j (t,x)) =
        fun j => A.evolution.configurationField θ j p := by
      funext j
      rw [hTranslated]
      change carrierField (F θ) j ((t,x) + (1,0)) = _
      rw [hPoint,← CarrierUncutEvolution.field_development A.evolution θ j]
      cases j with
      | inl ij => exact congrArg (fun g : Tensor => g ij.1 ij.2 - flat4 ij.1 ij.2) hg.eq_of_nhds
      | inr u => exact hφ.eq_of_nhds
    rw [hRead]
    exact (A.prices.configuration (t+1) (Ioo_subset_Icc_self hTime) θ x).trans_lt hSmall
  · change ∀ᶠ q in 𝓝 (t,x), ((F θ).1 (q.1+1,q.2)).IsSymm
    have hc : Continuous (fun q : Four => (q.1+1,q.2)) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    have hSym : ∀ᶠ q in 𝓝 p, ((F θ).1 q).IsSymm := by
      refine Filter.mem_of_superset hNear fun q hq => ?_
      obtain ⟨hPos,_,hAssemble,_,_⟩ := hSlab.adm θ q hq
      change ((F θ).1 q).IsSymm
      rw [hAssemble]
      exact QG.Scalar.Geometry.ADM.assemble_symm _ _ _ (Matrix.isHermitian_iff_isSymm.mp hPos.1)
    have hCont : Tendsto (fun q : Four => (q.1+1,q.2)) (𝓝 ((t,x) : Four)) (𝓝 p) :=
      hc.continuousAt
    exact hCont.eventually hSym
  · intro j
    rw [hTranslated]
    have hd : DifferentiableAt ℝ (carrierField (F θ) j) p := by
      cases j with
      | inl ij =>
        exact (((hSlab.metric_three θ ij.1 ij.2).contDiffAt hNear).sub
          contDiffAt_const).differentiableAt (by decide)
      | inr u =>
        exact ((hSlab.scalar_three θ).contDiffAt hNear).differentiableAt (by decide)
    have hD : DifferentiableAt ℝ (fun q : Four => q+(1,0)) (t,x) :=
      differentiableAt_id.add (differentiableAt_const (1,0))
    rw [← hPoint] at hd
    exact hd.comp (t,x) hD
  · intro k
    rw [hTranslated,d4_translate,hPoint]
    exact (A.readout_rate hp hg hφ k.1 k.2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (weakScale_nonneg hS))

set_option maxHeartbeats 3500000 in
/-- One stationary selection gives the smooth charged first flight. On
each physical offer of that flight the same cubic graph supplies the
constraints, generator gauge rates and the literal Fourier entrance on
the second wait. The restarted time origin can be chosen after the graph. -/
theorem eventually_exists_carrierFirstFlight_fourierReopen_with_sharpPhaseRates (c : Constants)
    {B η δ α ξ κ : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1)
    (hα : 0 < α) (hξ : ξ ≤ α) (hgap : 3 * α < κ) (hκ : κ < 3 / 2) :
    ∃ B' K₀ C : ℝ, ∃ J Jφ K : ℝ≥0∞, 0 ≤ B' ∧ 0 ≤ K₀ ∧ 0 ≤ C ∧ J < ∞ ∧ Jφ < ∞ ∧ K < ∞ ∧
      ∀ᶠ S : ℝ in atTop,
        ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
        ∀ d : CarrierData, CarrierInput S Q B d →
          ∃ (a : ℝ → Aux) (Z : ℝ → Development),
            QG.Canonical.solvesCarrier c Q d a Z ∧ auxPrice Q 12 a (B' * weakScale S ^ 2) ∧
            CarrierEntranceGraph Q S B' a ∧ S ^ (-1 + δ) < 1 ∧
            (∀ θ, Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S ^ (-1 + δ)) ∧
              ∃ p : Four, ‖p‖ ≤ K₀ * weakScale S ^ 2 ∧ Lab.Flight c (Z θ) (Icc (-2) 5) p) ∧
            ∀ t ∈ Icc (-2 : ℝ) 5, ∀ v, RestartInput S ξ v →
              ∃ R : CarrierOfferFourierReopening c S Q α κ J v Z t,
                (∀ τ, ∃ E : CarrierReopenedFourierEntrance c Q t τ v Z R.auxiliary
                  (K * reopenedFourierValueBudget c J Jφ S α ξ κ)
                  (K * reopenedFourierRateBudget c J S α ξ κ),
                  κ < 1 → ∀ θ x (k : ReducedRate),
                    |d4 (carrierField (E.extension θ) k.2) k.1 (τ,x)| ≤ C * weakScale S ∧
                    ∃ D, HasDerivAt (fun φ => d4 (carrierField (E.extension φ) k.2) k.1 (τ,x)) D θ ∧
                      |D| ≤ C * weakScale S) ∧
                ∀ θ, let Z₀ := Z θ
                  let H₀ := fun x => offerDensityValues Z₀ (t,x)
                  let D₀ := fun x => offerDensityRates c Z₀ (t,x)
                  let φ₀ := fun x => Z₀.2 (t,x)
                  let H₁ := reopenedOfferValues c v Z₀ t (R.auxiliary θ)
                  let D₁ := reopenedOfferRates c v Z₀ t (R.auxiliary θ)
                  let φ₁ := fun x => Z₀.2 (t,x) + v.q sc 0 x
                  RegularOfferDensity c H₀ D₀ φ₀ ∧ RegularOfferDensity c H₁ D₁ φ₁ ∧
                  (fieldsOfOfferDensity c H₀ D₀ φ₀).AdmEquations c ProperChange.slicePotentials ∧
                  (fieldsOfOfferDensity c H₁ D₁ φ₁).AdmEquations c ProperChange.slicePotentials ∧
                  OfferGeneratorGaugeRatesEqual (offerGenerator c H₀ D₀ φ₀) (offerGenerator c H₁ D₁ φ₁) := by
  obtain ⟨P⟩ := exists_reducedTaylorData c
  obtain ⟨M⟩ := exists_reducedMassTaylor
  let W := carrierStationaryWindow c B hB
  obtain ⟨Gmax,_,CZ,B',K₀,hB',hK₀,hFlight⟩ :=
    eventually_exists_carrierFirstWait_flight_of_stationaryWindow c P M hB W hη hηδ hδ
  obtain ⟨_,J,Jφ,K,_,hJ,hJφ,hK,hOffer⟩ :=
    exists_eventually_carrierWholeSpace_fourierReopen_of_stationaryWindow c P M hB W
      (ρ := 7) (T := 8) (by norm_num) (by norm_num) hα hξ hgap hκ
  obtain ⟨_,_,Jcfg,_,_,hJcfg,hConfiguration⟩ :=
    exists_eventually_carrierWholeSpace_offerWithConfiguration_of_stationaryWindow c P M hB W
      (ρ := 7) (T := 8) (by norm_num) (by norm_num) hη (hηδ.trans hδ)
  let κ₀ := if κ < 1 then κ else 0
  have hκ₀ : κ₀ < 1 := by
    dsimp only [κ₀]
    split
    · assumption
    · norm_num
  obtain ⟨r,C₁,hr,hC₁,hSharp⟩ := exists_eventually_reopenedFourier_sharp_rates c
    (le_max_right Gmax 0) (hξ.trans_lt (by linarith)) hκ₀
  obtain ⟨r₂,C₂,hr₂,hC₂,hAngular⟩ := exists_eventually_reopenedFourier_angular_rates c hJcfg
    (le_max_right (Gmax+1) 0) (hηδ.trans hδ) (hξ.trans_lt (by linarith)) hκ₀
  have hDecay : Tendsto (fun S : ℝ => CZ * (S ^ η * weakScale S ^ 2)) atTop (𝓝 0) := by
    have hSq := ((tendsto_weakScale_power (b := η / 2) (by linarith)).pow 2).const_mul CZ
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hSq
    apply hSq.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
    rw [mul_pow, ← Real.rpow_mul_natCast hS.le]
    norm_num
  refine ⟨B',K₀,max C₁ C₂,J,Jφ,K,hB',hK₀,hC₁.trans (le_max_left _ _),hJ,hJφ,hK,?_⟩
  filter_upwards [hFlight,hOffer,hConfiguration,hSharp,hAngular,
    hDecay.eventually_lt_const (lt_min hr hr₂),eventually_gt_atTop (1 : ℝ)]
    with S hFlight hOffer hConfiguration hSharp hAngular hSmall hS
  intro Q hSQ hQ d hd
  obtain ⟨a,E,F,A,hSolve,hAux,hGraph,he,hSelected,hSlab,hGerm,_,hPhase⟩ := hFlight Q hSQ hQ d hd
  obtain ⟨a₀,E₀,_,_,_,hSelect₀,_,hReady⟩ := hOffer Q hSQ hQ d hd
  have hEntrance : E.development = E₀.development :=
    congrArg Prod.snd (Option.some.inj (hSelected.symm.trans hSelect₀))
  obtain ⟨a₁,E₁,_,_,_,hSelect₁,_,hConfig⟩ := hConfiguration Q hSQ hQ d hd
  have hEntrance₁ : E.development = E₁.development :=
    congrArg Prod.snd (Option.some.inj (hSelected.symm.trans hSelect₁))
  have hZ : (fun θ => carrierAtPhysicalDates (F θ)) = fun θ => carrierCanonicalDevelopment (F θ) :=
    funext fun θ => carrierAtPhysicalDates_eq_canonical (F θ)
  rw [hZ] at hSolve hPhase
  refine ⟨a,fun θ => carrierCanonicalDevelopment (F θ),hSolve,hAux,hGraph,he,?_,?_⟩
  · intro θ
    obtain ⟨hSlab,p,hP,_,hFlight⟩ := hPhase θ
    exact ⟨hSlab,p,hP,hFlight⟩
  · intro t ht v hv
    have hTime : t+1 ∈ Ioo (-7 : ℝ) 7 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    obtain ⟨R,hInit⟩ := hReady F (hEntrance ▸ hSlab) t hTime v hv
    refine ⟨R,fun τ => ?_,fun θ => ?_⟩
    · obtain ⟨E'⟩ := hInit τ
      refine ⟨E',fun hκ1 θ x => ?_⟩
      have hp : ((t+1,x) : Four) ∈ carrierSignedSlab (7 : ℝ) := ⟨hTime,mem_univ _⟩
      have hCone : ((t+1,x) : Four) ∈ carrierConeRegion 7 (5 * (1 + 7) + 1) x :=
        carrierConeRegion_own_centre (ρ := 7) (p := (t+1,x)) hp
      have hGraphBound : ‖R.graph‖ ≤ carrierReopenRadius S κ₀ := by
        simpa only [κ₀, ite_eq_left hκ1] using R.graph_bound
      have hOld (φ : ℝ) :=
        sharp_old_offer_data (A x) hSlab hTime (hGerm x φ (t+1,x) hCone).1
          (hGerm x φ (t+1,x) hCone).2 hSmall hS.le
      obtain ⟨hConf,hSym,hDiff,hRates⟩ := hOld θ
      have hPointwise := hSharp (Q := Q) (t := t) (τ := τ)
        (Z := fun φ => carrierCanonicalDevelopment (F φ)) (z := R.graph)
        hv R.graph_real hGraphBound E' θ x (hConf.trans_le (min_le_left _ _)) hSym hDiff hRates
      have hRateMono : max Gmax 0 ≤ max (Gmax+1) 0 := max_le_max (by linarith) le_rfl
      have hRates₂ (k : ReducedRate) := (hRates k).trans
        (mul_le_mul_of_nonneg_right hRateMono (weakScale_nonneg hS.le))
      have hOldAngular (k : ReducedRate) : ∃ D, HasDerivAt
          (fun φ => d4 (carrierField (carrierCanonicalDevelopment (F φ)) k.2) k.1 (t,x)) D θ ∧
          |D| ≤ max (Gmax+1) 0 * weakScale S := by
        obtain ⟨D,hDeriv,hBound⟩ := (A x).readout_angular_rate hp
          (fun φ => (hGerm x φ (t+1,x) hCone).1) (fun φ => (hGerm x φ (t+1,x) hCone).2) θ k
        have hEq (φ : ℝ) : d4 (carrierField (carrierCanonicalDevelopment (F φ)) k.2) k.1 (t,x) =
            d4 (carrierField (F φ) k.2) k.1 (t+1,x) := by
          rw [← carrierAtPhysicalDates_eq_canonical]
          have hField : carrierField (carrierAtPhysicalDates (F φ)) k.2 =
              fun q => carrierField (F φ) k.2 (q+(1,0)) := by
            cases k.2 <;> rfl
          rw [hField,d4_translate]
          simp
        refine ⟨D,?_,?_⟩
        · simpa only [hEq] using hDeriv
        · rw [← Real.norm_eq_abs]
          exact hBound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (weakScale_nonneg hS.le))
      have hAng := hAngular (Q := Q) (t := t) (τ := τ)
        (Z := fun φ => carrierCanonicalDevelopment (F φ)) (z := R.graph)
        hv R.graph_real hGraphBound E' (hConfig F (hEntrance₁ ▸ hSlab) t hTime).2 θ x
        (fun φ => (hOld φ).1.trans_le (min_le_right _ _)) (fun φ => (hOld φ).2.1)
        (fun φ => (hOld φ).2.2.1) hRates₂ hOldAngular
      intro k
      obtain ⟨D,hD,hBound⟩ := hAng k
      exact ⟨(hPointwise k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (weakScale_nonneg hS.le)),
        D,hD,hBound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (weakScale_nonneg hS.le))⟩
    · have hOld := carrierWholeSpace_oldOfferDensity_regular hSlab hTime θ
      have hNew := reopenedOfferDensity_regular hOld hv (R.auxiliary_regular θ) (R.residual θ).1
      obtain ⟨hConstraints,hGauge⟩ := carrierWholeSpace_reopenedOffer_actualConstraintsAndGaugeRates
        hSlab hTime hv R.auxiliary_regular R.residual θ
      exact ⟨hOld,hNew,carrierWholeSpace_oldOffer_admEquations hSlab hTime θ,hConstraints,hGauge⟩

theorem eventually_exists_carrierFirstFlight_fourierReopen_with_sharpRates (c : Constants)
    {B η δ α ξ κ : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1)
    (hα : 0 < α) (hξ : ξ ≤ α) (hgap : 3 * α < κ) (hκ : κ < 3 / 2) :
    ∃ B' K₀ C : ℝ, ∃ J Jφ K : ℝ≥0∞, 0 ≤ B' ∧ 0 ≤ K₀ ∧ 0 ≤ C ∧ J < ∞ ∧ Jφ < ∞ ∧ K < ∞ ∧
      ∀ᶠ S : ℝ in atTop,
        ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
        ∀ d : CarrierData, CarrierInput S Q B d →
          ∃ (a : ℝ → Aux) (Z : ℝ → Development),
            QG.Canonical.solvesCarrier c Q d a Z ∧ auxPrice Q 12 a (B' * weakScale S ^ 2) ∧
            CarrierEntranceGraph Q S B' a ∧ S ^ (-1 + δ) < 1 ∧
            (∀ θ, Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S ^ (-1 + δ)) ∧
              ∃ p : Four, ‖p‖ ≤ K₀ * weakScale S ^ 2 ∧ Lab.Flight c (Z θ) (Icc (-2) 5) p) ∧
            ∀ t ∈ Icc (-2 : ℝ) 5, ∀ v, RestartInput S ξ v →
              ∃ R : CarrierOfferFourierReopening c S Q α κ J v Z t,
                (∀ τ, ∃ E : CarrierReopenedFourierEntrance c Q t τ v Z R.auxiliary
                  (K * reopenedFourierValueBudget c J Jφ S α ξ κ)
                  (K * reopenedFourierRateBudget c J S α ξ κ),
                  κ < 1 → ∀ θ x (k : ReducedRate),
                    |d4 (carrierField (E.extension θ) k.2) k.1 (τ,x)| ≤ C * weakScale S) ∧
                ∀ θ, let Z₀ := Z θ
                  let H₀ := fun x => offerDensityValues Z₀ (t,x)
                  let D₀ := fun x => offerDensityRates c Z₀ (t,x)
                  let φ₀ := fun x => Z₀.2 (t,x)
                  let H₁ := reopenedOfferValues c v Z₀ t (R.auxiliary θ)
                  let D₁ := reopenedOfferRates c v Z₀ t (R.auxiliary θ)
                  let φ₁ := fun x => Z₀.2 (t,x) + v.q sc 0 x
                  RegularOfferDensity c H₀ D₀ φ₀ ∧ RegularOfferDensity c H₁ D₁ φ₁ ∧
                  (fieldsOfOfferDensity c H₀ D₀ φ₀).AdmEquations c ProperChange.slicePotentials ∧
                  (fieldsOfOfferDensity c H₁ D₁ φ₁).AdmEquations c ProperChange.slicePotentials ∧
                  OfferGeneratorGaugeRatesEqual (offerGenerator c H₀ D₀ φ₀) (offerGenerator c H₁ D₁ φ₁) := by
  obtain ⟨B',K₀,C,J,Jφ,K,hB',hK₀,hC,hJ,hJφ,hK,hFlight⟩ :=
    eventually_exists_carrierFirstFlight_fourierReopen_with_sharpPhaseRates c hB hη hηδ hδ hα hξ hgap hκ
  refine ⟨B',K₀,C,J,Jφ,K,hB',hK₀,hC,hJ,hJφ,hK,hFlight.mono ?_⟩
  intro S hS Q hSQ hQ d hd
  obtain ⟨a,Z,hSolve,hPrice,hGraph,hSmall,hSlab,hOffers⟩ := hS Q hSQ hQ d hd
  refine ⟨a,Z,hSolve,hPrice,hGraph,hSmall,hSlab,?_⟩
  intro t ht v hv
  obtain ⟨R,hEntrance,hReg⟩ := hOffers t ht v hv
  refine ⟨R,fun τ => ?_,hReg⟩
  obtain ⟨E,hRates⟩ := hEntrance τ
  exact ⟨E,fun hκ θ x k => (hRates hκ θ x k).1⟩

theorem eventually_exists_carrierFirstFlight_fourierReopen (c : Constants)
    {B η δ α ξ κ : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1)
    (hα : 0 < α) (hξ : ξ ≤ α) (hgap : 3 * α < κ) (hκ : κ < 3 / 2) :
    ∃ B' K₀ : ℝ, ∃ J Jφ K : ℝ≥0∞, 0 ≤ B' ∧ 0 ≤ K₀ ∧ J < ∞ ∧ Jφ < ∞ ∧ K < ∞ ∧
      ∀ᶠ S : ℝ in atTop,
        ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
        ∀ d : CarrierData, CarrierInput S Q B d →
          ∃ (a : ℝ → Aux) (Z : ℝ → Development),
            QG.Canonical.solvesCarrier c Q d a Z ∧ auxPrice Q 12 a (B' * weakScale S ^ 2) ∧
            CarrierEntranceGraph Q S B' a ∧ S ^ (-1 + δ) < 1 ∧
            (∀ θ, Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S ^ (-1 + δ)) ∧
              ∃ p : Four, ‖p‖ ≤ K₀ * weakScale S ^ 2 ∧ Lab.Flight c (Z θ) (Icc (-2) 5) p) ∧
            ∀ t ∈ Icc (-2 : ℝ) 5, ∀ v, RestartInput S ξ v →
              ∃ R : CarrierOfferFourierReopening c S Q α κ J v Z t,
                (∀ τ, Nonempty (CarrierReopenedFourierEntrance c Q t τ v Z R.auxiliary
                  (K * reopenedFourierValueBudget c J Jφ S α ξ κ)
                  (K * reopenedFourierRateBudget c J S α ξ κ))) ∧
                ∀ θ, let Z₀ := Z θ
                  let H₀ := fun x => offerDensityValues Z₀ (t,x)
                  let D₀ := fun x => offerDensityRates c Z₀ (t,x)
                  let φ₀ := fun x => Z₀.2 (t,x)
                  let H₁ := reopenedOfferValues c v Z₀ t (R.auxiliary θ)
                  let D₁ := reopenedOfferRates c v Z₀ t (R.auxiliary θ)
                  let φ₁ := fun x => Z₀.2 (t,x) + v.q sc 0 x
                  RegularOfferDensity c H₀ D₀ φ₀ ∧ RegularOfferDensity c H₁ D₁ φ₁ ∧
                  (fieldsOfOfferDensity c H₀ D₀ φ₀).AdmEquations c ProperChange.slicePotentials ∧
                  (fieldsOfOfferDensity c H₁ D₁ φ₁).AdmEquations c ProperChange.slicePotentials ∧
                  OfferGeneratorGaugeRatesEqual (offerGenerator c H₀ D₀ φ₀) (offerGenerator c H₁ D₁ φ₁) := by
  obtain ⟨B',K₀,C,J,Jφ,K,hB',hK₀,hC,hJ,hJφ,hK,hFlight⟩ :=
    eventually_exists_carrierFirstFlight_fourierReopen_with_sharpRates c hB hη hηδ hδ hα hξ hgap hκ
  refine ⟨B',K₀,J,Jφ,K,hB',hK₀,hJ,hJφ,hK,hFlight.mono ?_⟩
  intro S hS Q hSQ hQ d hd
  obtain ⟨a,Z,hSolve,hPrice,hGraph,hSmall,hSlab,hOffers⟩ := hS Q hSQ hQ d hd
  refine ⟨a,Z,hSolve,hPrice,hGraph,hSmall,hSlab,?_⟩
  intro t ht v hv
  obtain ⟨R,hEntrance,hReg⟩ := hOffers t ht v hv
  exact ⟨R,fun τ => ⟨(hEntrance τ).choose⟩,hReg⟩

end QG.Scalar.Geometry.AuxiliaryPrice
