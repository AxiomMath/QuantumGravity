import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierWholeSpaceGluing

/-! The whole-space physical development supplied by the common uncut carrier entrance. -/

noncomputable section
open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Gauge

open private tendsto_weakScale_power from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

/-- The cutoff comparison, prices and source identity on a single cone,
with the constrained entrance fixed across all translations. -/
structure CarrierLocalizedUncutPatch {c : Constants} {Q : ℝ} {d : CarrierData} {a₀ : ℝ → Aux}
    (E : CarrierEntranceSlice c Q d a₀) (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    (ρ S Gmax CM CZ η R : ℝ) (o : Space3) where
  valueDensity : ReducedComponent → ModeDensity
  rateDensity : ReducedRate → ModeDensity
  source : ReducedComponent → HarmonicLp 1
  velocity : ReducedRate → CylinderL2
  evolution : CarrierUncutEvolution c P M Q ρ source velocity
  value_eq : ∀ j l, sourceDensity 2 (source j) l =ᵐ[volume] valueDensity j l
  conjugate : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (source j))
  rate_eq : ∀ k, ⇑(velocity k) =ᵐ[phaseFrequencyMeasure] fun q => rateDensity k q.1 q.2
  trace : E.AgreesOn valueDensity rateDensity (ball o R)
  prices : CarrierUncutPhysicalPrices S Gmax CM CZ η evolution
  symmetric : ∀ i j : Index, source (.inl (i,j)) = source (.inl (j,i))
  gradient : ∀ (i : Axis) j l, (fun ξ => velocity (i.succ,j) (l,ξ)) =ᵐ[volume]
    phaseModeDerivative Q i (sourceDensity 2 (source j)) l
  comparison : ∃ (B₀ : ℝ) (u : ℕ → ℝ → CylinderReducedState), CarrierUncutComparison S B₀ evolution u

/-- The positive ADM margin and the localized entrance give the
signed physical cone on the same priced uncut solution. -/
theorem CarrierLocalizedUncutPatch.cone {c : Constants} {Q : ℝ} {d : CarrierData} {a₀ : ℝ → Aux}
    {E : CarrierEntranceSlice c Q d a₀} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {ρ S Gmax CM CZ η R : ℝ} {o : Space3}
    (A : CarrierLocalizedUncutPatch E P M ρ S Gmax CM CZ η R o) (hρ : 0 < ρ) (θ : ℝ)
    (hADM : ∀ p ∈ carrierSignedSlab ρ, CarrierADMPrice ((A.evolution.development θ).1 p)) :
    CarrierConePatch c ρ R o (E.development θ) (A.evolution.development θ) := by
  obtain ⟨B₀,u,hU⟩ := A.comparison
  obtain ⟨hMetric,hScalar,hReduced⟩ := hU.development_three_reduced A.conjugate A.gradient θ
  refine ⟨hMetric,hScalar,hReduced,hADM,?_,?_⟩
  · intro x hx
    obtain ⟨hg,hφ,hgD,hφD,_⟩ := hU.development_entrance_firstJet hρ A.gradient A.value_eq A.rate_eq
      (E.slice θ) θ x (fun j => (A.trace θ).1 j x hx) (fun k => (A.trace θ).2 k x hx)
    exact ⟨hg,hφ,fun k => Matrix.ext fun i j => by
      rw [matrixD_apply,matrixD_apply]; exact hgD k i j,hφD⟩
  · intro p hp
    exact (hU.development_einstein_on_cone hρ A.conjugate A.gradient A.value_eq A.rate_eq
      (E.slice θ) θ (A.trace θ).1 (A.trace θ).2 (fun q hq => hADM q ⟨hq,mem_univ _⟩)
      p hp.1.1 hp.2).1

/-- The Lebesgue and counting measure carrier prices select a common
phasewise harmonic development on the whole open signed slab.
All local cutoff limits have exactly its germs on their comparison cones. -/
theorem eventually_exists_carrierWholeSpaceUncut_of_stationaryWindow (c : Constants) (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) {B ρ T η : ℝ} (hB : 0 ≤ B) (W : CarrierStationaryWindow c B) (hρ : 0 < ρ) (hρT : ρ < T)
    (hη : 0 < η) (hη₁ : η < 1)
    (property : (ℝ → CylinderReducedState) → Prop)
    (hProperty : CarrierUncutStateProperty P M ρ property) :
    let R := 5 * (1 + ρ) + 1
    ∃ Gmax CM CZ A₀ : ℝ, 0 ≤ Gmax ∧ 0 ≤ CM ∧ 0 ≤ CZ ∧ 0 ≤ A₀ ∧
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a₀ : ℝ → Aux) (E : CarrierEntranceSlice c Q d a₀) (F : ℝ → Development)
        (A : ∀ o : Space3, CarrierLocalizedUncutPatch E P M ρ S Gmax CM CZ η R o),
        auxPrice Q 45 a₀ (A₀ * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S A₀ a₀ ∧
        selectedCarrierEntrance (S := S) (Q := Q) W d = some (a₀, E.development) ∧
        CarrierWholeSpaceSlab c ρ E.development F ∧
        (∀ o θ p, p ∈ carrierConeRegion ρ R o →
          (F θ).1 =ᶠ[𝓝 p] ((A o).evolution.development θ).1 ∧
          (F θ).2 =ᶠ[𝓝 p] ((A o).evolution.development θ).2) ∧
        (∀ o, property (A o).evolution.state) ∧
        ∃ D ≥ (0 : ℝ), ∀ θ : ℝ, ∀ p : Four, p ∈ carrierSignedSlab ρ →
          ∀ (j : ReducedComponent) (L : List Index), L ≠ [] → (L.length ≤ 2 ∨ L.length = 3 ∧ L.count 0 ≤ 1) →
            ‖exteriorD4Word L (carrierField (F θ) j) p‖ ≤ D := by
  intro R
  have hR : 0 < R := by dsimp [R]; linarith
  have hRo : R < R + 1 := by linarith
  obtain ⟨Gmax,CM,CZ,A₀,hGmax,hCM,hCZ,hA₀,h⟩ :=
    eventually_exists_carrierLocalized_uncut_priced_of_stationaryWindow c P M hB W hρ hρT
      hR hRo hη property hProperty
  obtain ⟨r,hr,hNear⟩ := exists_carrierNearFlat_adm
  have hdecay : Tendsto (fun S : ℝ => CZ * (S ^ η * (weakScale S) ^ 2)) atTop (𝓝 0) := by
    have hbase := tendsto_weakScale_power (b := η / 2) (by linarith)
    have hsq := (hbase.pow 2).const_mul CZ
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hsq
    apply hsq.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
    rw [mul_pow, ← Real.rpow_mul_natCast hS.le]
    norm_num
  refine ⟨Gmax,CM,CZ,A₀,hGmax,hCM,hCZ,hA₀,?_⟩
  filter_upwards [h,hdecay.eventually_lt_const hr] with S h hSmall
  intro Q hSQ hQ d hd
  obtain ⟨D,hD,hData⟩ := h Q hSQ hQ
  obtain ⟨a₀,E,hAux,hGraph,hSelected,hLocal⟩ := hData d hd
  have hP (o : Space3) :
      ∃ A : CarrierLocalizedUncutPatch E P M ρ S Gmax CM CZ η R o,
        property A.evolution.state ∧ ∀ θ : ℝ, ∀ p : Four, p.1 ∈ Ioo (-ρ) ρ →
          ∀ (j : ReducedComponent) (L : List Index), L ≠ [] → (L.length ≤ 2 ∨ L.length = 3 ∧ L.count 0 ≤ 1) →
            ‖exteriorD4Word L (carrierField (A.evolution.development θ) j) p‖ ≤ D := by
    let β : ContDiffBump o := ⟨R,R+1,hR,hRo⟩
    obtain ⟨V,G,a,v,U,hV,hReal,hG,hTrace,hPrice,hSym,hGrad,hJet,hState,hCompare⟩ := hLocal o β rfl rfl
    exact ⟨⟨V,G,a,v,U,hV,hReal,hG,hTrace,hPrice,hSym,hGrad,hCompare⟩,hState,hJet⟩
  choose A hState hJet using hP
  have hPatch (o : Space3) (θ : ℝ) :
      CarrierConePatch c ρ R o (E.development θ) ((A o).evolution.development θ) := by
    apply (A o).cone hρ θ
    intro p hp
    obtain ⟨hPos,hN,_,hAssemble,hDet,hVelocity⟩ := (A o).prices.development_adm hSmall hNear
      (A o).symmetric θ p (Ioo_subset_Icc_self hp.1)
    have hN₀ : 0 < blockLapse (((A o).evolution.development θ).1 p) := by linarith
    exact ⟨hPos,hN₀,hAssemble,hDet,hVelocity⟩
  have hCover (p : Four) (hp : p ∈ carrierSignedSlab ρ) : ∃ o : Space3, p ∈ carrierConeRegion ρ R o := by
    refine ⟨p.2,hp,?_⟩
    have ht : |p.1| < ρ := abs_lt.mpr hp.1
    dsimp [R]
    rw [dist_self]
    linarith
  obtain ⟨F,hF,hGerm⟩ := exists_carrierWholeSpaceSlab_of_coneCover hρ hPatch hCover
  refine ⟨a₀,E,F,A,hAux,hGraph,hSelected,hF,hGerm,hState,D,hD,?_⟩
  intro θ p hp j L hL hLen
  obtain ⟨o,ho⟩ := hCover p hp
  have hh := hGerm o θ p ho
  have hField : carrierField (F θ) j =ᶠ[𝓝 p] carrierField ((A o).evolution.development θ) j := by
    filter_upwards [hh.1,hh.2] with q hg hφ
    cases j with
    | inl ij => exact congrArg (fun g : Tensor => g ij.1 ij.2 - flat4 ij.1 ij.2) hg
    | inr j => exact hφ
  rw [(exteriorD4Word_eventuallyEq hField L).eq_of_nhds]
  exact hJet o θ p hp.1 j L hL hLen

theorem eventually_exists_carrierWholeSpaceUncut_with_state_property (c : Constants) (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) {B ρ T η : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ) (hρT : ρ < T)
    (hη : 0 < η) (hη₁ : η < 1)
    (property : (ℝ → CylinderReducedState) → Prop)
    (hProperty : CarrierUncutStateProperty P M ρ property) :
    let R := 5 * (1 + ρ) + 1
    ∃ Gmax CM CZ A₀ : ℝ, 0 ≤ Gmax ∧ 0 ≤ CM ∧ 0 ≤ CZ ∧ 0 ≤ A₀ ∧
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a₀ : ℝ → Aux) (E : CarrierEntranceSlice c Q d a₀) (F : ℝ → Development)
        (A : ∀ o : Space3, CarrierLocalizedUncutPatch E P M ρ S Gmax CM CZ η R o),
        auxPrice Q 45 a₀ (A₀ * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S A₀ a₀ ∧
        CarrierWholeSpaceSlab c ρ E.development F ∧
        (∀ o θ p, p ∈ carrierConeRegion ρ R o →
          (F θ).1 =ᶠ[𝓝 p] ((A o).evolution.development θ).1 ∧
          (F θ).2 =ᶠ[𝓝 p] ((A o).evolution.development θ).2) ∧
        (∀ o, property (A o).evolution.state) ∧
        ∃ D ≥ (0 : ℝ), ∀ θ : ℝ, ∀ p : Four, p ∈ carrierSignedSlab ρ →
          ∀ (j : ReducedComponent) (L : List Index), L ≠ [] → (L.length ≤ 2 ∨ L.length = 3 ∧ L.count 0 ≤ 1) →
            ‖exteriorD4Word L (carrierField (F θ) j) p‖ ≤ D := by
  intro R
  obtain ⟨Gmax, CM, CZ, A₀, hGmax, hCM, hCZ, hA₀, hSelect⟩ :=
    eventually_exists_carrierWholeSpaceUncut_of_stationaryWindow c P M hB (carrierStationaryWindow c B hB)
      hρ hρT hη hη₁ property hProperty
  refine ⟨Gmax, CM, CZ, A₀, hGmax, hCM, hCZ, hA₀, hSelect.mono ?_⟩
  intro S hS Q hSQ hQ d hd
  obtain ⟨a₀, E, F, A, hAux, hGraph, _, hF, hGerm, hState, hJet⟩ := hS Q hSQ hQ d hd
  exact ⟨a₀, E, F, A, hAux, hGraph, hF, hGerm, hState, hJet⟩

theorem eventually_exists_carrierWholeSpaceUncut (c : Constants) (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) {B ρ T η : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ) (hρT : ρ < T)
    (hη : 0 < η) (hη₁ : η < 1) :
    let R := 5 * (1 + ρ) + 1
    ∃ Gmax CM CZ A₀ : ℝ, 0 ≤ Gmax ∧ 0 ≤ CM ∧ 0 ≤ CZ ∧ 0 ≤ A₀ ∧
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
    ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a₀ : ℝ → Aux) (E : CarrierEntranceSlice c Q d a₀) (F : ℝ → Development)
        (A : ∀ o : Space3, CarrierLocalizedUncutPatch E P M ρ S Gmax CM CZ η R o),
        auxPrice Q 45 a₀ (A₀ * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S A₀ a₀ ∧
        CarrierWholeSpaceSlab c ρ E.development F ∧
        (∀ o θ p, p ∈ carrierConeRegion ρ R o →
          (F θ).1 =ᶠ[𝓝 p] ((A o).evolution.development θ).1 ∧
          (F θ).2 =ᶠ[𝓝 p] ((A o).evolution.development θ).2) ∧
        ∃ D ≥ (0 : ℝ), ∀ θ : ℝ, ∀ p : Four, p ∈ carrierSignedSlab ρ →
          ∀ (j : ReducedComponent) (L : List Index), L ≠ [] → (L.length ≤ 2 ∨ L.length = 3 ∧ L.count 0 ≤ 1) →
            ‖exteriorD4Word L (carrierField (F θ) j) p‖ ≤ D := by
  intro R
  obtain ⟨Gmax,CM,CZ,A₀,hGmax,hCM,hCZ,hA₀,hSelect⟩ :=
    eventually_exists_carrierWholeSpaceUncut_with_state_property c P M hB hρ hρT hη hη₁
      (fun _ => True) (carrierUncutStateProperty_true P M ρ)
  refine ⟨Gmax,CM,CZ,A₀,hGmax,hCM,hCZ,hA₀,hSelect.mono ?_⟩
  intro S hS Q hSQ hQ d hd
  obtain ⟨a₀,E,F,A,hAux,hGraph,hF,hGerm,_,hJet⟩ := hS Q hSQ hQ d hd
  exact ⟨a₀,E,F,A,hAux,hGraph,hF,hGerm,hJet⟩

end QG.Scalar.Geometry.AuxiliaryPrice
