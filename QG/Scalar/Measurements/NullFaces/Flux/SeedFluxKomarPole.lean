import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarAngular
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarBondi
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarIntegralDefs
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarTransportPole
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimShiftJets
import QG.Scalar.Measurements.NullFaces.Curvature.StationGraphFlux

/-! Evaluation of the Cartesian equatorial charge on the original signed moves. -/

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory Fields
open Geometry.Gauge (matrixD matrixD_apply pullMetric)
open private base base_d4 pole_coords slopeU stereo from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_chart_point flatRicci_stereo_pole
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private reciprocity_d4_germ from QG.Scalar.Fields.Slices.WaitSourceReciprocity
open private seedRicci_poleFirstJet from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciAngularTrace
open private seedPolarLie_sectionU from QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimShiftJets
open private basis_at_direction from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAxial

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {b τ : ℝ} {χ : Test} {θ : Param}

private theorem seedFluxKomar_time (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {r : ℝ}, (0,r) ∈ D.patch →
    let p := facePastArealPole 0 r
    let K (a : QuotientPoint) := -D.k a
    let E (a : QuotientPoint) := D.k a * (D.V a / a.2)
    ∀ {G : Metric4} {Φ : Function4}, G =ᶠ[𝓝 p] facePastArealMetric K E →
      Φ =ᶠ[𝓝 p] D.φ ∘ base →
      matrixD G 0 p =
        !![-slopeU E p,slopeU K p,0,0; slopeU K p,0,0,0; 0,0,0,0; 0,0,0,0] ∧
      d4 Φ 0 p = φu D r := by
  intro D r ha p K E G Φ hG hΦ
  have hOpen : P.U ×ˢ P.S ∈ 𝓝 ((0:ℝ),r) :=
    (P.open_u.prod P.open_s).mem_nhds ⟨ha.1,ha.2.1⟩
  have hk := (contDiffOn_infty.mp P.fields.smooth.1 1).contDiffAt hOpen
  have hv := (contDiffOn_infty.mp P.fields.smooth.2.1 1).contDiffAt hOpen
  have hK : DifferentiableAt ℝ K (0,r) := hk.neg.differentiableAt_one
  have hE : DifferentiableAt ℝ E (0,r) :=
    (hk.mul (hv.div contDiffAt_snd (ne_of_gt ha.2.2))).differentiableAt_one
  constructor
  · ext i j
    rw [matrixD_apply]
    refine (reciprocity_d4_germ (hG.fun_comp fun M => M i j) 0).trans ?_
    change d4 (fun q => facePastArealMetric K E q i j) 0 p = _
    rw [seedRicci_poleFirstJet hK hE]
    fin_cases i <;> fin_cases j <;> simp [p,Matrix.cons_val_three]
  · have hp : base p = (0,r) := (pole_coords 0 r).1
    have hd := ((D.chart.2.2.1 1).2.2.contDiffAt (D.chart.1.mem_nhds ha)).differentiableAt_one
    rw [reciprocity_d4_germ hΦ]
    change d4 (fun q => D.φ (base q)) 0 p = _
    rw [base_d4 (hp.symm ▸ hd)]
    change fderiv ℝ D.φ (base p) (1,0) = φu D r
    rw [hp]
    exact (seedPolarLie_sectionU hd).deriv.symm

private theorem seedFluxKomar_pole (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source},
      completeIn D Ju → Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ {ξ η : Four → Four},
        let u := movePoints D.g D.field (Au-Ru) ξ
        let v := movePoints D.g D.field (Av-Rv) η
        polarGauge D.q D.patch ξ u → polarGauge D.q D.patch η v →
        Bondi D u.1 → Bondi D v.1 →
        ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3),
          let n := O (axis 0);
          -(b^2 * ∑ i : Axis, n i * faceKomarCutDensity c D.g D.field v ξ 0 i.succ (0,b • n)) =
            seedFluxKomarRim D v (P.polarLieCoordinate ξ) n / c.gamma := by
  intro D Ju Ru Au Jv Rv Av hJu hRu hAu hRv hAv ξ η u v hGu hGv hBu hBv O n
  let r := D.rim
  let p := facePastArealPole 0 r
  let Y := flatRicci_chart D.q O
  let G := pullMetric Y D.g
  let m := pullMetric Y v.1
  have ha : ((0:ℝ),r) ∈ D.patch := D.chart.2.1 ⟨P.rim_pos,le_rfl⟩
  have hp : base p = (0,r) := (pole_coords 0 r).1
  have hk := (D.chart.2.2.2 (0,r) ha).1
  have hr : 0 < r := P.rim_pos
  have hQ : (0:ℝ) < 4*r^2 := mul_pos (by norm_num) (sq_pos_of_pos hr)
  have hn : ‖O (axis 0)‖ = 1 := by rw [O.norm_map]; simp [axis]
  have hξ : ContDiffAt ℝ 1 ξ (radialMap D.q (0,r) n) := hGu.1 (0,r) ha n hn 1
  have hξ' : ContDiffAt ℝ 1 ξ (Y p) := by
    rw [show Y p = _ from flatRicci_chart_point D.q O p,hp,
      show stereo p = axis 0 from flatRicci_stereo_pole _ _]
    exact hξ
  obtain ⟨Z,hLink,hZ,hα,hβ,hZA,hZr,hZd⟩ :=
    P.signedGreen_seedFluxKomarChart hχ hz hJu hRu hAu hGu hBu O
  obtain ⟨hDiv,hGrad,hShift,h00,h01⟩ :=
    P.signedGreen_seedFluxKomarAngular hχ hz hRv hAv hGv O ξ Z hξ hZA hZd
  have hFlux := P.signedGreen_komar_transport_pole hχ hz hRv hAv hGv O ha hξ' hZ hLink
  change -(faceKomarCutDensity c G (D.field ∘ Y) (m,v.2 ∘ Y) Z 0 1 p) / 4 =
    (D.q (0,D.rim)).2 ^ 2 * ∑ i : Axis, n i *
      faceKomarCutDensity c D.g D.field v ξ 0 i.succ (radialMap D.q (0,D.rim) n) at hFlux
  simp only [radialMap,D.ends.2.2.2] at hFlux
  obtain ⟨hG,hφ,hg,hR,h₂,h₃,_,hφr,_⟩ := P.seedFluxPole_background hχ hz O ha
  obtain ⟨ht,hφu⟩ := seedFluxKomar_time P hχ hz ha hG hφ
  have hGs : ContDiffAt ℝ 2 G p :=
    (P.signedGreen_seedRicci_chart hχ hz hRv hAv hGv hBv O (hp.symm ▸ ha)).1.congr_of_eventuallyEq hG
  obtain ⟨hm,hms,_,_,hψ,_⟩ := P.signedGreen_seedFluxPole_direction hχ hz hRv hAv hGv hBv O ha
  have h := seedFluxKomar_bondi c (g := G) (φ := D.field ∘ Y) (u := (m,v.2 ∘ Y)) (X := Z)
    hk hQ hg ht hR h₂ h₃ hGs hms hm hZr
  rw [← hFlux,neg_div,neg_neg,eq_div_iff (QG.Geometry.gamma_pos c).ne',
    div_mul_eq_mul_div,mul_comm _ c.gamma,h]
  dsimp only [m,Y,p,n,r,Function.comp_apply,seedFluxKomarRim,seedRicciClock]
  rw [hφu,hφr,hψ,hα,hβ,h01,← h00,← hShift,← (neg_eq_iff_eq_neg.mpr hDiv),
    ← (neg_eq_iff_eq_neg.mpr hGrad)]
  dsimp only [r,v,D,Canonical.Null.φr] at hk hr ⊢
  field_simp [hr.ne',hk.ne']
  ring

/-- The charge with the second field moved and the first gauge on the
Cartesian equator. The sign is fixed by the oriented quotient chart. -/
theorem stationGraphCharge_rim (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source},
      completeIn D Ju → Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ {ξ η : Four → Four},
        let u := movePoints D.g D.field (Au-Ru) ξ
        let v := movePoints D.g D.field (Av-Rv) η
        polarGauge D.q D.patch ξ u → polarGauge D.q D.patch η v →
        Bondi D u.1 → Bondi D v.1 →
        -stationGraphCharge D 0 v ξ b =
          (∫ n : Angle, seedFluxKomarRim D v (P.polarLieCoordinate ξ) n.val ∂solid) / c.gamma := by
  intro D Ju Ru Au Jv Rv Av hJu hRu hAu hRv hAv ξ η u v hGu hGv hBu hBv
  rw [stationGraphCharge,seedKomarGraphCharge,QG.Geometry.surfaceFlux,
    ← integral_const_mul,← integral_neg,← integral_div]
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
  have h := seedFluxKomar_pole P hχ hz hJu hRu hAu hRv hAv hGu hGv hBu hBv O
  rw [hO] at h
  exact h

end QG.Scalar.Measurements.Stations
