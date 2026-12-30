import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxPullJacobian
import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciGreen
import QG.Scalar.Measurements.NullFaces.Curvature.SeedStokesCurrent

/-! The actual moved Green current transported to the rotated pole. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open QG.Canonical.Null (polarGauge)
open QG.Canonical.ProperChange (RegularOn)
open QG.Scalar.Geometry.Gauge (coordinate pullMetric)
open scoped ContDiff Topology Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base pole_coords stereo from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_chart_point flatRicci_stereo_pole
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicci_chart_smooth from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private SeedDiamondRawInputs.seedRicciPhysicalPatch_open
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciGreen
open private seedStokes_ADM from QG.Scalar.Measurements.NullFaces.Curvature.SeedStokesCurrent

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The spherical graph density of the two actual moved Green fields is
minus one quarter of the pulled density in the clock slot at the pole.
The rotation sends the pole axis to the physical direction of evaluation. -/
theorem SeedDiamondRawInputs.signedGreen_twoGauges_pole_flux
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J₁ J₂ R₁ R₂ A₁ A₂ : Source},
      Green c D.g D.field D.slab J₁ R₁ true → Green c D.g D.field D.slab J₁ A₁ false →
      Green c D.g D.field D.slab J₂ R₂ true → Green c D.g D.field D.slab J₂ A₂ false →
      ∀ {Xs Xc : Four → Four},
      let U := movePoints D.g D.field (A₁ - R₁) Xs
      let V := movePoints D.g D.field (A₂ - R₂) Xc
      polarGauge D.q D.patch Xs U → polarGauge D.q D.patch Xc V →
      ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) (n : Space3), O (axis 0) = n →
      ∀ {u r : ℝ}, (u,r) ∈ D.patch →
      let p := facePastArealPole u r
      let Y := flatRicci_chart D.q O
      let ρ (s : ℝ) := (D.q (u,s)).2
      let t (s : ℝ) := (D.q (u,s)).1
      let j (i : Index) := einsteinScalarLagrangeCurrent c D.g D.field U V i (radialMap D.q (u,r) n)
      ρ r ^ 2 * (deriv ρ r * j 0 - deriv t r * ∑ i : Axis, n i * j i.succ) =
        -(einsteinScalarLagrangeCurrent c (pullMetric Y D.g) (D.field ∘ Y)
          (pullMetric Y U.1, U.2 ∘ Y) (pullMetric Y V.1, V.2 ∘ Y) 0 p) / 4 := by
  intro D J₁ J₂ R₁ R₂ A₁ A₂ hR₁ hA₁ hR₂ hA₂ Xs Xc U V hs hc O n hO u r ha p Y ρ t j
  let S := seedRicciPhysicalPatch D
  let W := base ⁻¹' D.patch
  have hS : IsOpen S := SeedDiamondRawInputs.seedRicciPhysicalPatch_open P hχ hz
  have hW : IsOpen W := D.chart.1.preimage ((coordinate 0).prod (coordinate 1)).continuous
  have hp : base p = (u,r) := (pole_coords u r).1
  have hpW : p ∈ W := by
    change base p ∈ D.patch
    exact hp.symm ▸ ha
  have hY : ContDiffOn ℝ 2 Y W := fun w hw =>
    ((seedRicci_chart_smooth O ((D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds hw))).of_le
      (by norm_num)).contDiffWithinAt
  have hPoint : Y p = radialMap D.q (u,r) n := by
    rw [show Y p = _ from flatRicci_chart_point D.q O p, hp,
      show stereo p = axis 0 from flatRicci_stereo_pole _ _, hO]
  have hn : ‖n‖ = 1 := by rw [← hO,O.norm_map]; simp [axis]
  have hpS : Y p ∈ S :=
    (P.seedRicciPhysicalPatch_geometry hχ hz (Y p)).mpr ⟨(u,r),ha,n,hn,hPoint.symm⟩
  have hDate (q : Four) (hq : q ∈ S) : q.1 ∈ D.slab := by
    obtain ⟨a,ha',m,_,rfl⟩ := (P.seedRicciPhysicalPatch_geometry hχ hz q).mp hq
    have h := (show a ∈ P.U ×ˢ (P.S ∩ Ioi 0) from ha')
    exact P.date a ⟨h.1,h.2.1⟩
  obtain ⟨hg,hφ,hSym,hUM,hUφ,hUSym,_⟩ := P.signedGreen_bondiEuler hχ hz hR₁ hA₁ hs
  obtain ⟨_,_,_,hVM,hVφ,hVSym,_⟩ := P.signedGreen_bondiEuler hχ hz hR₂ hA₂ hc
  have hRegular : RegularOn (D.g,D.field) S :=
    ⟨fun i j m => (hg i j).of_le (by simp), fun m => hφ.of_le (by simp),
      fun q hq => ⟨hSym q hq,(seedStokes_ADM D q (hDate q hq)).1,
        QG.Scalar.Measurements.Stations.station_metric_det D q (hDate q hq)⟩⟩
  have hRaw : (u,r) ∈ P.U ×ˢ (P.S ∩ Ioi 0) := ha
  have hRaw' : (u,r) ∈ P.U ×ˢ P.S := ⟨hRaw.1,hRaw.2.1⟩
  have hq : ContDiffAt ℝ 3 D.q (u,r) := (D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds ha)
  obtain ⟨hJ,hRead⟩ := seedFluxPull_pole_normal hq
    (P.fields.orientation (u,r) hRaw' hRaw.2.2).1
    (P.seedFluxQuotientDet_neg hRaw' hRaw.2.2.le) O j
  have hCurrent := congrFun
    (faceWard_current_pullMetric_on_abs c hW hS hpW hpS hY hRegular
      hUM hVM hUφ hVφ hUSym hVSym hJ) 0
  rw [hPoint] at hCurrent
  change einsteinScalarLagrangeCurrent c (pullMetric Y D.g) (D.field ∘ Y)
      (pullMetric Y U.1, U.2 ∘ Y) (pullMetric Y V.1, V.2 ∘ Y) 0 p =
    (|(QG.Scalar.Geometry.Gauge.jacobian Y p).det| •
      ((QG.Scalar.Geometry.Gauge.jacobian Y p)⁻¹ *ᵥ j)) 0 at hCurrent
  rw [hCurrent,hRead,hO]
  ring

end QG.Scalar.Laboratory
