import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxPull
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxScreen
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxContractionBondi
import QG.Scalar.Measurements.NullFaces.Flux.StationGraphFluxRay
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxSum

/-! Angular integration of the actual current on the two signed Green moves. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory Fields QG.Boson
open Geometry.Gauge (coordinate pullMetric)
open private flatRicci_chart from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private basis_at_direction from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAxial
open private base pole_coords from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {b τ : ℝ} {χ : Test} {θ : Param} {positive : Bool}

/-- The density in the areal parameter, including the physical solid
angle and the two-component normalization for the angular tensor. -/
theorem stationRayCurrent_solid (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source},
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ {ξ η : Four → Four},
        let u := movePoints D.g D.field (Au-Ru) ξ
        let v := movePoints D.g D.field (Av-Rv) η
        polarGauge D.q D.patch ξ u → polarGauge D.q D.patch η v →
        Bondi D u.1 → Bondi D v.1 →
        ∀ r ∈ Ioc 0 D.rim,
          (∫ n : Angle, stationRayCurrent D u v r n ∂solid) = stationFluxSolid D u v r := by
  intro D Ju Ru Au Jv Rv Av hRu hAu hRv hAv ξ η u v hGu hGv hBu hBv r hr
  apply integral_congr_ae
  apply Eventually.of_forall
  intro n
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  obtain ⟨E,hE⟩ := basis_at_direction n.val hn
  let F := EuclideanSpace.basisFun Axis ℝ
  let O := F.equiv E (Equiv.refl Axis)
  have hO : O (axis 0) = n.val := by
    have hF : F 0 = axis 0 := by simp [F,axis]
    rw [← hF,show O (F 0) = E 0 from OrthonormalBasis.equiv_apply_basis ..,hE]
  let p := facePastArealPole 0 r
  let Y := flatRicci_chart D.q O
  let G := pullMetric Y D.g
  let U : Source := (pullMetric Y u.1,u.2 ∘ Y)
  let V : Source := (pullMetric Y v.1,v.2 ∘ Y)
  have ha : ((0:ℝ),r) ∈ D.patch := D.chart.2.1 hr
  have hp : base p ∈ D.patch := (pole_coords 0 r).1.symm ▸ ha
  have hB : -D.k (0,r) < 0 := neg_neg_of_pos (D.chart.2.2.2 _ ha).1
  have hQ : (0:ℝ) < 4*r^2 := mul_pos (by norm_num) (sq_pos_of_pos hr.1)
  obtain ⟨hG,hφ,hg,hR,h₂,h₃,_⟩ := P.seedFluxPole_background hχ hz O ha
  have hGs : ContDiffAt ℝ 2 G p :=
    (P.signedGreen_seedRicci_chart hχ hz hRu hAu hGu hBu O hp).1.congr_of_eventuallyEq hG
  have hφs : DifferentiableAt ℝ (D.field ∘ Y) p :=
    (((D.chart.2.2.1 1).2.2.contDiffAt (D.chart.1.mem_nhds hp)).differentiableAt_one.comp p
      ((coordinate 0).prod (coordinate 1)).differentiableAt).congr_of_eventuallyEq hφ
  obtain ⟨hU,hUs,hUf,hUd,hU₀,_⟩ := P.signedGreen_seedFluxPole_direction hχ hz
    hRu hAu hGu hBu O ha
  obtain ⟨hV,hVs,hVf,hVd,hV₀,_⟩ := P.signedGreen_seedFluxPole_direction hχ hz
    hRv hAv hGv hBv O ha
  have hflux : stationRayCurrent D u v r n =
      -(einsteinScalarLagrangeCurrent c G (D.field ∘ Y) U V 0 p) / 4 :=
    P.signedGreen_twoGauges_pole_flux hχ hz hRu hAu hRv hAv hGu hGv O n.val hO ha
  have hchart := seedFlux_current_bondi c (g := G) (u := U) (v := V) hB hQ hg hR h₂ h₃ hGs hφs
    hU hUs hUf hV hVs hVf
  have hUV := P.signedGreen_twoGauges_pole_screen hχ hz
    hRu hAu hRv hAv hGu hBu hGv hBv hr n O hO
  have hVU := P.signedGreen_twoGauges_pole_screen hχ hz
    hRv hAv hRu hAu hGv hBv hGu hBu hr n O hO
  rw [hflux,hchart]
  dsimp only [U,V,Function.comp_apply]
  rw [hUV,hVU,hUd,hVd,hU₀,hV₀,hO,QG.Geometry.dot3_comm (tangentBlock D v.1 (0,r) n.val)]
  ring

/-- With only the first source compact, the uncorrected modes sum
absolutely to the reversed equatorial form minus the gauge charge. -/
theorem stationGraphFlux_signedModeSum (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationConeControl D → ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
    Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
    Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
    ∀ X Y : Four → Four,
      let u := movePoints D.g D.field (Au-Ru) X
      let v := movePoints D.g D.field (Av-Rv) Y
      polarGauge D.q D.patch X u → polarGauge D.q D.patch Y v → Bondi D u.1 → Bondi D v.1 →
      let w (j : ModeIndex) (r : ℝ) :=
        stationFluxMode D u j r * deriv (stationFluxMode D v j) r -
        deriv (stationFluxMode D u j) r * stationFluxMode D v j r
      (∀ j, IntegrableOn (w j) (Ioc 0 D.rim)) ∧
      Summable (fun j => ∫ r in Ioc 0 D.rim, |w j r|) ∧
      HasSum (fun j => ∫ r in Ioc 0 D.rim, w j r)
        (stationEquatorForm D (Av-Rv) (Au-Ru) - stationGraphCharge D 0 v X b) := by
  intro D hc Ju Ru Au Jv Rv Av hJ hRu hAu hRv hAv X Y u v hX hY hu hv w
  obtain ⟨hi,ha,hs,ht⟩ := P.signedGreen_stationFluxMode_integral_hasSum hχ hz
    hRu hAu hRv hAv hX hY hu hv
  have h := stationGraphFlux_signedRayLimit P hχ hz hc hJ hRu hAu hRv hAv X Y hX hY
  have h' : Tendsto (fun s => (∫ r in s..D.rim, stationFluxSolid D u v r) +
      stationGraphCharge D 0 v X b) (𝓝[>] 0)
        (𝓝 (stationEquatorForm D (Av-Rv) (Au-Ru))) := by
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsGT P.rim_pos] with s hs'
    apply congrArg (· + stationGraphCharge D 0 v X b)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (show s ≤ (P.realize hχ hz).rim from hs'.2.le)]
    exact fun r hr => stationRayCurrent_solid P hχ hz hRu hAu hRv hAv hX hY hu hv r
      ⟨hs'.1.trans_le hr.1,hr.2⟩
  have hsum := tendsto_nhds_unique (ht.add_const (stationGraphCharge D 0 v X b)) h'
  exact ⟨hi,ha,eq_sub_of_add_eq hsum ▸ hs.summable.hasSum⟩

/-- The signed mode sum on the original compact incident family. -/
theorem stationGraphFlux_modeSum (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationConeControl D → ∀ (U : StationEnergyFamily D positive) (J K : StationCompactSource D),
    ∀ X Y : Four → Four,
      let u := movePoints D.g D.field (U.A J.slab - U.R J.slab) X
      let v := movePoints D.g D.field (U.A K.slab - U.R K.slab) Y
      polarGauge D.q D.patch X u → polarGauge D.q D.patch Y v → Bondi D u.1 → Bondi D v.1 →
      let w (j : ModeIndex) (r : ℝ) :=
        stationFluxMode D u j r * deriv (stationFluxMode D v j) r -
        deriv (stationFluxMode D u j) r * stationFluxMode D v j r
      (∀ j, IntegrableOn (w j) (Ioc 0 D.rim)) ∧
      Summable (fun j => ∫ r in Ioc 0 D.rim, |w j r|) ∧
      HasSum (fun j => ∫ r in Ioc 0 D.rim, w j r)
        (-(2*c.hbar*(pairAmp (U.incident J) (U.incident K)).im) - stationGraphCharge D 0 v X b) := by
  intro D hc U J K X Y
  obtain ⟨hRu,hAu,_⟩ := U.green J.slab
  obtain ⟨hRv,hAv,_⟩ := U.green K.slab
  have h := stationGraphFlux_signedModeSum P hχ hz hc J.property hRu hAu hRv hAv X Y
  rw [← stationEquatorForm_incident U J K]
  exact h

end QG.Scalar.Measurements.Stations
