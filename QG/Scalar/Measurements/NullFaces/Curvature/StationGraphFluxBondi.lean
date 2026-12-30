import QG.Scalar.Measurements.NullFaces.Curvature.StationGraphFlux
import QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarTip
import QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarTipRim

/-! The graph flux in two regular gauges, with the exact remaining upper-rim charge. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology NNReal ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z} {positive : Bool}

open QG.Boson QG.Scalar.Fields QG.Scalar.Geometry
open scoped InnerProductSpace Matrix.Norms.Frobenius

variable {C τ : ℝ} {χ : Test} {θ : Param} {H : Harmonics}

/-- The original first field vanishes at the rim. The two puncture charges
vanish in the limit. Moving both fields leaves the single indicated charge
of the already moved second field against the first displacement. -/
theorem stationGraphFlux_signedBondiLimit (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationConeControl D → ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
    Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
    Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
    let u := Au-Ru
    let v := Av-Rv
    ∃ (V : Set ℝ) (T : ℝ → ℝ), IsOpen V ∧ Icc 0 b ⊆ V ∧ ContDiffOn ℝ ∞ T V ∧
      MapsTo T V D.slab ∧ T 0 = D.future ∧ T b = 0 ∧
      (∀ r ∈ Icc 0 b, T r ∈ Icc 0 D.future ∧ ∃ s ∈ Icc 0 D.rim, D.q (0,s) = (T r,r)) ∧
      (∀ s ∈ Icc 0 D.rim, (D.q (0,s)).2 ∈ Icc 0 b ∧ T (D.q (0,s)).2 = (D.q (0,s)).1) ∧
      ∀ Xs Xc : Four → Four,
        let u' := movePoints D.g D.field u Xs
        let v' := movePoints D.g D.field v Xc
        polarGauge D.q D.patch Xs u' → polarGauge D.q D.patch Xc v' →
        Tendsto (fun δ => stationGraphFlux D T u' v' δ + stationGraphCharge D T v' Xs b)
          (𝓝[>] 0) (𝓝 (stationEquatorForm D (Av-Rv) (Au-Ru))) := by
  intro D hCone Ju Ru Au Jv Rv Av hJ hRu hAu hRv hAv u v
  obtain ⟨V,T,hV,hB,hT,hSlab,hTip,hRim,hGraph,hRev,ht,hM⟩ :=
    stationGraphFlux_signed P hχ hz hCone hJ hRu hAu hRv hAv
  refine ⟨V,T,hV,hB,hT,hSlab,hTip,hRim,hGraph,hRev,?_⟩
  intro Xs Xc u' v' hs hc
  have h₀ := hT.continuousOn.continuousAt (hV.mem_nhds (hB (left_mem_Icc.mpr P.radius_pos.le)))
  have hOuter : stationGraphCharge D T u Xc b = 0 :=
    P.signedGreen_komar_outer_zero hχ hz hJ hRu hAu hRim Xc
  obtain ⟨h₁,h₂⟩ := P.signedGreen_twoGauges_inner_komar_tendsto hχ hz
    hRu hAu hRv hAv hs hc h₀ hTip hGraph
  change Tendsto (stationGraphCharge D T u Xc) (𝓝[>] 0) (𝓝 0) at h₁
  change Tendsto (stationGraphCharge D T v' Xs) (𝓝[>] 0) (𝓝 0) at h₂
  have h := (ht.sub h₁).add h₂
  rw [sub_zero,add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    (nhdsWithin_le_nhds (Iio_mem_nhds P.radius_pos) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Iio b)]
      with δ hδ hb
  rw [hM Xs Xc hs hc δ ⟨hδ,hb.le⟩,hOuter]
  abel

/-- The limit for two compact sources in one incident family. -/
theorem stationGraphFlux_bondiLimit (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationConeControl D → ∀ (U : StationEnergyFamily D positive) (J K : StationCompactSource D),
    let u := U.A J.slab - U.R J.slab
    let v := U.A K.slab - U.R K.slab
    ∃ (V : Set ℝ) (T : ℝ → ℝ), IsOpen V ∧ Icc 0 b ⊆ V ∧ ContDiffOn ℝ ∞ T V ∧
      MapsTo T V D.slab ∧ T 0 = D.future ∧ T b = 0 ∧
      (∀ r ∈ Icc 0 b, T r ∈ Icc 0 D.future ∧ ∃ s ∈ Icc 0 D.rim, D.q (0,s) = (T r,r)) ∧
      (∀ s ∈ Icc 0 D.rim, (D.q (0,s)).2 ∈ Icc 0 b ∧ T (D.q (0,s)).2 = (D.q (0,s)).1) ∧
      ∀ Xs Xc : Four → Four,
        let u' := movePoints D.g D.field u Xs
        let v' := movePoints D.g D.field v Xc
        polarGauge D.q D.patch Xs u' → polarGauge D.q D.patch Xc v' →
        Tendsto (fun δ => stationGraphFlux D T u' v' δ + stationGraphCharge D T v' Xs b)
          (𝓝[>] 0) (𝓝 (-(2*c.hbar*(pairAmp (U.incident J) (U.incident K)).im))) := by
  intro D hc U J K
  obtain ⟨hRu,hAu,_⟩ := U.green J.slab
  obtain ⟨hRv,hAv,_⟩ := U.green K.slab
  have h := stationGraphFlux_signedBondiLimit P hχ hz hc J.property hRu hAu hRv hAv
  rw [← stationEquatorForm_incident U J K]
  exact h

end QG.Scalar.Measurements.Stations
