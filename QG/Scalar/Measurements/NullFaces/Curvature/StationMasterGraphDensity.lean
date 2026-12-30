import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphApprox
import QG.Scalar.Measurements.NullFaces.Curvature.StationMasterFamily

/-! Approximation of the affine energy domain from annular graph data. -/

noncomputable section

open Set
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ b C : ℝ} {χ : Test} {θ : Param} {positive : Bool}

/-- On the given incident family, arbitrary shallow graph realizations of
smooth annular configurations yield density in the entire energy domain.
The signed representatives and their moves are fixed before all targets. -/
theorem stationMaster_graphDensity (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D C positive → (positive = false → z = 0 ∧ θ.1 = 0) →
    FacePolarCertified D → ∀ E : StationEquatorFamily D,
    ∃ (W : StationEnergyFamily D positive)
      (V : ∀ J : StationCompactSource D, SeedMasterMove P hχ hz (W.A J.slab-W.R J.slab)),
      W.toStationEquatorFamily = E ∧ (∀ J H, W.read H J.val = (V J).read H) ∧
      ∀ H : Harmonics,
        (∀ f : ModeIndex → ℝ → ℝ, (Function.support f).Finite → (∀ j, ContDiff ℝ ∞ (f j)) →
          (∀ j, tsupport (f j) ⊆ Ioo 0 P.rim) → ∀ t > (0:ℝ),
          ∃ s ∈ Ioc 0 t, ∃ J : StationCompactSource D,
            seedMasterGraphTrace s P.rim ((V J).wave positive H) f) →
        ∀ F, energyDomain positive D.B F → ∀ ε > (0:ℝ),
          ∃ J, completeIn D J ∧ energyForm positive D.B (W.read H J-F) < ENNReal.ofReal ε := by
  intro D hS hv hD E
  obtain ⟨W,hW,hV⟩ := stationMaster_family P hχ hz hS hv hD E
  choose V hRead using hV
  refine ⟨W,V,hW,hRead,fun H hLift => ?_⟩
  obtain ⟨s₀,hs₀,hEstimate⟩ := seedMaster_graphApprox P hχ hz hS hv
  have hB : 0 < D.B := D.regular.2.2.2.2.2.2.1
  apply faceEnergy_dense_of_core (D := D) (read := W.read H)
    (fun J hJ => W.read_energy H ⟨J,hJ⟩)
  intro F hFin hSmooth δ hδ
  have hF : energyDomain positive D.B F := faceEnergyDomain_smooth hB hSmooth
  obtain ⟨f,hfFin,hf,hsupp,hTrace⟩ := seedMaster_arealTarget P hχ hz F hFin hSmooth
  obtain ⟨L,hL,hE⟩ := hEstimate F hF f hfFin hf hsupp hTrace
  obtain ⟨s,hs,J,hData⟩ := hLift f hfFin hf hsupp (min s₀ (δ/(L+1))) (lt_min hs₀ (by positivity))
  obtain ⟨hR,hA,_⟩ := W.green J.slab
  have hCut := W.read_energy H J
  refine ⟨J.val,J.property,?_⟩
  rw [hRead J H] at hCut ⊢
  have hSmall : L*s < δ := by
    have hh := (le_div_iff₀ (by positivity : 0 < L+1)).mp (le_min_iff.mp hs.2).2
    linarith [hs.1]
  have hEnergy := hE s ⟨hs.1,(le_min_iff.mp hs.2).1⟩ hR hA (V J) H hCut hData
  rw [← ENNReal.toReal_lt_toReal (faceEnergy_sub hB hCut hF).2.2.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hδ.le]
  exact hEnergy.trans_lt hSmall

end QG.Scalar.Measurements.Stations
