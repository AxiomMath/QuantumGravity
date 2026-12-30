import QG.Scalar.Measurements.NullFaces.Curvature.StationGraphFluxBondi
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxGraph

/-! The signed Stokes comparison in areal radius, with a fixed equatorial charge. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory QG.Boson Fields
open QG.Geometry (UnitSphere surfaceFlux normalComponent)
open private seedKomar_norm_on_sphere from QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarGraphCuts

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {z : Label} {positive : Bool} {χ : Test} {θ : Param}

def stationRayCurrent (D : Diamond e b z) (u v : Source) (r : ℝ) (n : Angle) : ℝ :=
  let ρ (s : ℝ) := (D.q (0,s)).2
  let t (s : ℝ) := (D.q (0,s)).1
  let j (i : Index) := einsteinScalarLagrangeCurrent c D.g D.field u v i (radialMap D.q (0,r) n.val)
  ρ r ^ 2 * (deriv ρ r * j 0 - deriv t r * ∑ i : Axis, n.val i * j i.succ)

private theorem graphCharge_equator (D : Diamond e b z) (v : Source) (X : Four → Four)
    {T : ℝ → ℝ} (hT : T b = 0) :
    stationGraphCharge D T v X b = stationGraphCharge D 0 v X b := by
  unfold stationGraphCharge seedKomarGraphCharge surfaceFlux
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro n
  simp only [normalComponent,seedKomar_norm_on_sphere b D.regular.2.2.2.2.1 n,hT,Pi.zero_apply]

/-- The extrinsic radius tends to zero from the positive side of the
original punctured graph. Both polar changes occur on this one family. -/
theorem stationGraphFlux_signedRayLimit (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationConeControl D → ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
    Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
    Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
    ∀ X Y : Four → Four,
      let u := movePoints D.g D.field (Au-Ru) X
      let v := movePoints D.g D.field (Av-Rv) Y
      polarGauge D.q D.patch X u → polarGauge D.q D.patch Y v →
      Tendsto (fun s => (∫ r in s..D.rim, ∫ n : Angle, stationRayCurrent D u v r n ∂solid) +
        stationGraphCharge D 0 v X b)
        (𝓝[>] 0) (𝓝 (stationEquatorForm D (Av-Rv) (Au-Ru))) := by
  intro D hc Ju Ru Au Jv Rv Av hJ hRu hAu hRv hAv X Y u v hX hY
  obtain ⟨V,T,hV,hB,hT,_,_,hrim,_,hq,h⟩ := stationGraphFlux_signedBondiLimit P hχ hz hc hJ hRu hAu hRv hAv
  let ρ (s : ℝ) := (D.q (0,s)).2
  have h₀ : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have hρ : Tendsto ρ (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc' : ContinuousAt ρ 0 :=
        (P.smooth.continuousOn.continuousAt ((P.open_u.prod P.open_s).mem_nhds
          ⟨P.zero_u,h₀⟩)).snd.comp (continuous_const.prodMk continuous_id).continuousAt
      have ht : Tendsto ρ (𝓝[>] 0) (𝓝 (ρ 0)) := hc'.continuousWithinAt
      rwa [show ρ 0 = 0 from congrArg Prod.snd P.tip] at ht
    · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (P.open_s.mem_nhds h₀)] with s hs hS
      exact (P.fields.orientation (0,s) ⟨P.zero_u,hS⟩ hs).1
  have hlimit := (h X Y hX hY).comp hρ
  apply hlimit.congr'
  filter_upwards [Ioo_mem_nhdsGT P.rim_pos] with s hs
  have hr := P.signedGreen_twoGauges_graph_reparametrize hχ hz
    hRu hAu hRv hAv
    hX hY hV hB (hT.of_le (by simp)) hq hs.1 hs.2
  exact congrArg₂ (· + ·) hr (graphCharge_equator D v X hrim)

/-- The areal ray limit for two compact sources. -/
theorem stationGraphFlux_rayLimit (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationConeControl D → ∀ (U : StationEnergyFamily D positive) (J K : StationCompactSource D),
    ∀ X Y : Four → Four,
      let u := movePoints D.g D.field (U.A J.slab - U.R J.slab) X
      let v := movePoints D.g D.field (U.A K.slab - U.R K.slab) Y
      polarGauge D.q D.patch X u → polarGauge D.q D.patch Y v →
      Tendsto (fun s => (∫ r in s..D.rim, ∫ n : Angle, stationRayCurrent D u v r n ∂solid) +
        stationGraphCharge D 0 v X b)
        (𝓝[>] 0) (𝓝 (-(2*c.hbar*(pairAmp (U.incident J) (U.incident K)).im))) := by
  intro D hc U J K X Y
  obtain ⟨hRu,hAu,_⟩ := U.green J.slab
  obtain ⟨hRv,hAv,_⟩ := U.green K.slab
  have h := stationGraphFlux_signedRayLimit P hχ hz hc J.property hRu hAu hRv hAv X Y
  rw [← stationEquatorForm_incident U J K]
  exact h

end QG.Scalar.Measurements.Stations
