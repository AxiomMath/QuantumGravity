import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointLowSmooth

/-! Uniform compact bounds for the two low-mode remainders. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

/-- A single compact bound controls both low-mode remainders at every matching mark. -/
theorem stationJointLow (c : Constants)
    {Ω : Set ((Param × ℝ) × QuotientPoint)} (ho : IsOpen Ω)
    {k F U k₂ d₂ f₁ W : (Param × ℝ) × QuotientPoint → ℝ}
    (hk : ContDiffOn ℝ ∞ k Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (hU : ContDiffOn ℝ ∞ U Ω) (hk₂ : ContDiffOn ℝ ∞ k₂ Ω)
    (hd₂ : ContDiffOn ℝ ∞ d₂ Ω) (hf₁ : ContDiffOn ℝ ∞ f₁ Ω)
    (hW : ContDiffOn ℝ ∞ W Ω)
    {T : Set ((Param × ℝ) × QuotientPoint)} (ht : IsCompact T) (hsub : T ⊆ Ω)
    (hne : ∀ d ∈ T, k d ≠ 0 ∧ U d ≠ 0 ∧ W d ≠ 0) :
    ∃ C ≥ (1:ℝ), ∀ {x : Realized c} {e : Canonical.Background x} {z : Label} {τ b : ℝ}
        {χ : Test} {θ : Param} (P : SeedDiamondRawInputs e z τ b)
        (_hχ : Completion χ) (_hz : Seed c χ θ z) (L : SeedMasterLowChart P)
        (y : Param × ℝ) (p : QuotientPoint), p ∈ L.positive → (y,p) ∈ T →
        (∀ᶠ r in 𝓝 p, P.fields.k r = k (y,r) ∧ radialSliceDeriv P.fields.φ r = F (y,r) ∧
          angularSliceDeriv P.fields.φ r = U (y,r) ∧ k (y,r) = 1 + r.2^2*k₂ (y,r) ∧
          P.fields.V r = r.2 + r.2^3*d₂ (y,r) ∧ F (y,r) - U (y,r) = r.2 * f₁ (y,r) ∧
          seedMasterDipolePivot P r = r.2^5 * W (y,r)) →
        |seedMonopolePotential P p + 2 * P.fields.k p / p.2^2| ≤ C ∧
        |seedMasterPolarPotential P 2 p 1 1 + 12 * P.fields.k p / p.2^2| ≤ C := by
  let N : Set ℝ := ({0} : Set ℝ)ᶜ
  let Vₖ := Ω ∩ k ⁻¹' N
  let Vᵤ := Vₖ ∩ U ⁻¹' N
  let V := Vᵤ ∩ W ⁻¹' N
  have hN : IsOpen N := isClosed_singleton.isOpen_compl
  have hVₖ : IsOpen Vₖ := hk.continuousOn.isOpen_inter_preimage ho hN
  have hVᵤSub : Vᵤ ⊆ Ω := fun _ hd => hd.1.1
  have hVᵤ : IsOpen Vᵤ :=
    (hU.continuousOn.mono inter_subset_left).isOpen_inter_preimage hVₖ hN
  have hV : IsOpen V :=
    (hW.continuousOn.mono hVᵤSub).isOpen_inter_preimage hVᵤ hN
  have hVOmega : V ⊆ Ω := inter_subset_left.trans hVᵤSub
  have hTV : T ⊆ V := by
    intro d hd
    obtain ⟨hkNe, hUNe, hWNe⟩ := hne d hd
    exact ⟨⟨⟨hsub hd, hkNe⟩, hUNe⟩, hWNe⟩
  have hVNe : ∀ d ∈ V, k d ≠ 0 ∧ U d ≠ 0 ∧ W d ≠ 0 :=
    fun _ hd => ⟨hd.1.1.2, hd.1.2, hd.2⟩
  obtain ⟨hMonoSmooth, hDipSmooth⟩ := stationJointLowSmooth c hV
    (hk.mono hVOmega) (hF.mono hVOmega) (hU.mono hVOmega) (hk₂.mono hVOmega)
    (hd₂.mono hVOmega) (hf₁.mono hVOmega) (hW.mono hVOmega) hVNe
  obtain ⟨C₀, hC₀⟩ := ht.exists_bound_of_continuousOn (hMonoSmooth.continuousOn.mono hTV)
  obtain ⟨C₁, hC₁⟩ := ht.exists_bound_of_continuousOn (hDipSmooth.continuousOn.mono hTV)
  refine ⟨max 1 (max C₀ C₁), le_max_left _ _, ?_⟩
  intro x e z τ b χ θ P hχ hz L y p hp hyt hRead
  have hSlice {f : (Param × ℝ) × QuotientPoint → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) :
      ContDiffAt ℝ ∞ (fun r => f (y,r)) p :=
    (hf.contDiffAt (ho.mem_nhds (hsub hyt))).comp p (contDiffAt_const.prodMk contDiffAt_id)
  have hMono := stationJointMonopole P hχ hz (L.patch hχ hz hp)
    (hSlice hk₂) (hSlice hf₁) (hne (y,p) hyt).2.1
    (hRead.mono fun _ ⟨hkRead, hFRead, hURead, hkEq, hVRead, hDiff, _⟩ =>
      ⟨hkRead, hFRead, hURead, hkEq, hVRead, hDiff⟩)
  have hDip := stationJointDipole P hχ hz L hp
    (hSlice hd₂) (hSlice hW) (hne (y,p) hyt).2.2
    (hRead.mono fun _ ⟨hkRead, hFRead, hURead, hkEq, hVRead, _, hPivot⟩ =>
      ⟨hkRead, hFRead, hURead, hkEq, hVRead, hPivot⟩)
  rw [hMono, hDip]
  simpa only [Real.norm_eq_abs] using
    And.intro ((hC₀ (y,p) hyt).trans ((le_max_left C₀ C₁).trans (le_max_right (1 : ℝ) _)))
      ((hC₁ (y,p) hyt).trans ((le_max_right C₀ C₁).trans (le_max_right (1 : ℝ) _)))

end QG.Scalar.Measurements.Stations
