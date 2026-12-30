import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxPole
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimGauge

/-! The rim displacement in the rotated chart used for the Komar density. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap movePoints)
open QG.Canonical.Null (Bondi completeIn polarGauge)
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply)
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private base baseCLM_apply coord_unit den_pos pole_coords sphereFactor sphereFactor_pos
  stereo stereo_norm stereo_smooth stereoTangent stereographicDenominator
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_chart_point flatRicci_directions flatRicci_stereo_pole
  flatRicci_tangent_zero from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private flatRicci_stereoBasis from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciScreenDivergence
open private flatRicci_chartCut_contDiffAt flatRicci_chartTangent_contDiffAt
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciChartJets
open private seedBondiUnit_eq seedBondiParam_smooth
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiParametrization

set_option autoImplicit false
set_option maxHeartbeats 1400000

private def seedFluxKomarAngular (O : Space3 ≃ₗᵢ[ℝ] Space3) (X : FlatFaceRayPoint → FlatFaceRayPoint)
    (i : Index) (p : Four) : ℝ :=
  ⟪(X (flatRicciChartCut O p)).2, O (stereoTangent i p)⟫_ℝ / sphereFactor p

private def seedFluxKomarLift (O : Space3 ≃ₗᵢ[ℝ] Space3) (X : FlatFaceRayPoint → FlatFaceRayPoint)
    (p : Four) : Four :=
  (X (flatRicciChartCut O p)).1.1 • unit4 0 + (X (flatRicciChartCut O p)).1.2 • unit4 1 +
    seedFluxKomarAngular O X 2 p • unit4 2 + seedFluxKomarAngular O X 3 p • unit4 3

private theorem seedFluxKomarLift_base (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (X : FlatFaceRayPoint → FlatFaceRayPoint) (p : Four) :
    at4 (seedFluxKomarLift O X p) 0 = (X (flatRicciChartCut O p)).1.1 ∧
    at4 (seedFluxKomarLift O X p) 1 = (X (flatRicciChartCut O p)).1.2 := by
  simp only [← coordinate_apply, seedFluxKomarLift, map_add, map_smul, coord_unit]
  norm_num

private theorem seedFluxKomarLift_angular (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (X : FlatFaceRayPoint → FlatFaceRayPoint) (p : Four) (i : Fin 2) :
    at4 (seedFluxKomarLift O X p) i.succ.succ = seedFluxKomarAngular O X i.succ.succ p := by
  fin_cases i <;>
    norm_num [← coordinate_apply, seedFluxKomarLift, map_smul, coord_unit]

private theorem seedFluxKomarLift_contDiffAt (O : Space3 ≃ₗᵢ[ℝ] Space3)
    {X : FlatFaceRayPoint → FlatFaceRayPoint} {p : Four}
    (hX : ContDiffAt ℝ 1 X (flatRicciChartCut O p)) :
    ContDiffAt ℝ 1 (seedFluxKomarLift O X) p := by
  have hCut := hX.comp p ((flatRicci_chartCut_contDiffAt O p).of_le (by norm_num))
  have hden : ContDiffAt ℝ 1 stereographicDenominator p := by
    unfold stereographicDenominator
    fun_prop
  have hSphere : ContDiffAt ℝ 1 sphereFactor p :=
    contDiffAt_const.div (hden.pow 2) (pow_ne_zero _ (den_pos p).ne')
  have hAngular (i : Index) : ContDiffAt ℝ 1 (seedFluxKomarAngular O X i) p :=
    (hCut.snd.inner ℝ ((flatRicci_chartTangent_contDiffAt O i p).of_le (by norm_num))).div
      hSphere (sphereFactor_pos p).ne'
  exact (((hCut.fst.fst.smul contDiffAt_const).add (hCut.fst.snd.smul contDiffAt_const)).add
    ((hAngular 2).smul contDiffAt_const)).add ((hAngular 3).smul contDiffAt_const)

private theorem seedFluxKomarChart_cutDeriv (O : Space3 ≃ₗᵢ[ℝ] Space3) (p : Four) (i : Index) :
    fderiv ℝ (flatRicciChartCut O) p (unit4 i) =
      (flatRicci_directions i, O (stereoTangent i p)) := by
  let B := (coordinate 0).prod (coordinate 1)
  let U := O.toLinearIsometry.toContinuousLinearMap
  have hs := (stereo_smooth.differentiable (by norm_num) p).hasFDerivAt
  have h : HasFDerivAt (flatRicciChartCut O) (B.prod (U.comp (fderiv ℝ stereo p))) p :=
    B.hasFDerivAt.prodMk (U.hasFDerivAt.comp p hs)
  rw [h.fderiv]
  change (B (unit4 i), O (stereoTangent i p)) = _
  rw [show B (unit4 i) = flatRicci_directions i from baseCLM_apply i]

private theorem seedFluxKomarChart_tangent_expansion (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (p : Four) (w : Space3) (hw : ⟪O (stereo p), w⟫_ℝ = 0) :
    (⟪w, O (stereoTangent 2 p)⟫_ℝ / sphereFactor p) • O (stereoTangent 2 p) +
      (⟪w, O (stereoTangent 3 p)⟫_ℝ / sphereFactor p) • O (stereoTangent 3 p) = w := by
  obtain ⟨E, hE₀, hE₁, hE₂⟩ := flatRicci_stereoBasis p O
  have h := E.sum_repr' w
  rw [Fin.sum_univ_three, hE₀, hE₁, hE₂, hw, zero_smul, zero_add] at h
  simp only [real_inner_smul_left, smul_smul] at h
  have hScale (u : Space3) :
      ((Real.sqrt (sphereFactor p))⁻¹ * ⟪u, w⟫_ℝ) * (Real.sqrt (sphereFactor p))⁻¹ =
        ⟪w, u⟫_ℝ / sphereFactor p := by
    rw [show ((Real.sqrt (sphereFactor p))⁻¹ * ⟪u, w⟫_ℝ) *
        (Real.sqrt (sphereFactor p))⁻¹ =
        ⟪u, w⟫_ℝ * ((Real.sqrt (sphereFactor p))^2)⁻¹ by rw [← inv_pow]; ring,
      Real.sq_sqrt (sphereFactor_pos p).le, real_inner_comm u w, ← div_eq_mul_inv]
  rw [hScale, hScale] at h
  exact h

private theorem seedFluxKomarLift_cut_push (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (X : FlatFaceRayPoint → FlatFaceRayPoint) (p : Four)
    (hT : ⟪O (stereo p), (X (flatRicciChartCut O p)).2⟫_ℝ = 0) :
    fderiv ℝ (flatRicciChartCut O) p (seedFluxKomarLift O X p) = X (flatRicciChartCut O p) := by
  simp only [seedFluxKomarLift, map_add, map_smul, seedFluxKomarChart_cutDeriv,
    flatRicci_tangent_zero p 0 (Or.inl rfl), flatRicci_tangent_zero p 1 (Or.inr rfl), map_zero]
  apply Prod.ext
  · simp [flatRicci_directions]
  · simpa [seedFluxKomarAngular] using
      seedFluxKomarChart_tangent_expansion O p (X (flatRicciChartCut O p)).2 hT

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Pull the actual regular rim displacement into the rotated stereographic
chart. The normal and angular derivatives are expressed in the original
quotient and unit-sphere directions. -/
theorem SeedDiamondRawInputs.signedGreen_seedFluxKomarChart
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3),
        let X := P.polarLieCoordinate ξ
        let Y := flatRicci_chart D.q O
        let p := facePastArealPole 0 D.rim
        let a : FlatFaceRayPoint := ((0,D.rim), O (axis 0))
        ∃ Z : Four → Four,
          (∀ᶠ q in 𝓝 p, fderiv ℝ Y q (Z q) = ξ (Y q)) ∧ ContDiffAt ℝ 1 Z p ∧
          at4 (Z p) 0 = (X a).1.1 ∧ at4 (Z p) 1 = (X a).1.2 ∧
          (∀ i : Fin 2, at4 (Z p) i.succ.succ = ⟪(X a).2, O (axis i.succ)⟫_ℝ / 2) ∧
          d4 (fun q => at4 (Z q) 0) 1 p = 0 ∧
          ∀ i : Fin 2, d4 (fun q => at4 (Z q) 0) i.succ.succ p =
            2 * ((fderiv ℝ X a (0, O (axis i.succ))).1.1) := by
  intro D J R A hJ hR hA ξ v hGauge hBondi O X Y p a
  let C := flatRicciChartCut O
  let Z := seedFluxKomarLift O X
  have hRim := P.signedGreen_rimGauge hχ hz hJ hR hA hGauge hBondi
  have hAt := hRim.self_of_nhds
  have hBase : base p = (0,D.rim) := (pole_coords 0 D.rim).1
  have hCut : C p = a := by
    simp only [C, flatRicciChartCut, hBase, p, flatRicci_stereo_pole, a]
  have hNorm (q : Four) : ‖O (stereo q)‖ = 1 := by simp [stereo_norm]
  have hAxis : ‖O (axis 0)‖ = 1 := by simpa only [p, flatRicci_stereo_pole] using hNorm p
  have hAxis₀ : O (axis 0) ≠ 0 := norm_ne_zero_iff.mp (hAxis.trans_ne one_ne_zero)
  have hξ : ContDiffAt ℝ (↑(1 : ℕ)) ξ (seedBondiParametrize P.q a) := by
    have h : ContDiffAt ℝ (↑(1 : ℕ)) ξ (radialMap P.q (0,D.rim) (O (axis 0))) :=
      hGauge.1 (0,D.rim) hAt.1 (O (axis 0)) hAxis 1
    simpa only [seedBondiParametrize, a, seedBondiUnit_eq hAxis] using h
  have hX : ContDiffAt ℝ 1 X a :=
    P.polarLieCoordinate_smooth ⟨hAt.1.1,hAt.1.2.1⟩ hAt.1.2.2 hAxis₀ 1 hξ
  have hChart : Y = seedBondiParametrize P.q ∘ C := by
    funext q
    rw [show Y q = _ from flatRicci_chart_point D.q O q]
    simp only [C, flatRicciChartCut, Function.comp_apply, seedBondiParametrize, seedBondiUnit_eq (hNorm q)]
    rfl
  have hPush : ∀ᶠ q in 𝓝 p, fderiv ℝ Y q (Z q) = ξ (Y q) := by
    have hPatch : base p ∈ D.patch := hBase.symm ▸ hAt.1
    have hNear : ∀ᶠ q in 𝓝 p, base q ∈ D.patch :=
      ((coordinate 0).prod (coordinate 1)).continuous.continuousAt
        (D.chart.1.mem_nhds hPatch)
    filter_upwards [hNear] with q hq
    have hOpen := (P.open_u.prod P.open_s).mem_nhds
      (show base q ∈ P.U ×ˢ P.S from ⟨hq.1,hq.2.1⟩)
    have hqSmooth := (contDiffOn_infty.mp P.smooth 1).contDiffAt hOpen
    have hn := norm_ne_zero_iff.mp ((hNorm q).trans_ne one_ne_zero)
    have hDiff : DifferentiableAt ℝ (seedBondiParametrize P.q) (C q) :=
      (seedBondiParam_smooth hqSmooth hn).differentiableAt_one
    have hTan : ⟪O (stereo q), (X (C q)).2⟫_ℝ = 0 := by
      simpa only [X, C, flatRicciChartCut, seedBondiUnit_eq (hNorm q)] using
        P.polarLieCoordinate_tangent ⟨hq.1,hq.2.1⟩ hq.2.2 hn ξ
    rw [hChart, fderiv_comp q hDiff
      ((flatRicci_chartCut_contDiffAt O q).differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply, seedFluxKomarLift_cut_push O X q hTan]
    exact P.polarLieCoordinate_push ⟨hq.1,hq.2.1⟩ hq.2.2 hn ξ
  have hTan (i : Fin 2) : stereoTangent i.succ.succ p = (2 : ℝ) • axis i.succ := by
    fin_cases i <;> norm_num [p, flatRicci_stereoTangent_atPole]
  have hSphere : sphereFactor p = 4 := by
    have h₂ := (pole_coords 0 D.rim).2.2.1
    have h₃ := (pole_coords 0 D.rim).2.2.2
    norm_num [p, sphereFactor, stereographicDenominator, h₂, h₃]
  let F (w : FlatFaceRayPoint) := (X w).1.1
  have hF : DifferentiableAt ℝ F (C p) := by
    rw [hCut]
    exact hX.differentiableAt_one.fst.fst
  have hZ₀ : (fun q => at4 (Z q) 0) = fun q => F (C q) :=
    funext fun q => (seedFluxKomarLift_base O X q).1
  have hDerF (w : FlatFaceRayPoint) :
      fderiv ℝ F a w = ((fderiv ℝ X a) w).1.1 := by
    rw [show fderiv ℝ F a = _ from hX.differentiableAt_one.hasFDerivAt.fst.fst.fderiv]
    rfl
  have hXC : ContDiffAt ℝ 1 X (C p) := hCut.symm ▸ hX
  refine ⟨Z, hPush, seedFluxKomarLift_contDiffAt O hXC,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact (seedFluxKomarLift_base O X p).1.trans (congrArg F hCut)
  · exact (seedFluxKomarLift_base O X p).2.trans (congrArg (fun w => (X w).1.2) hCut)
  · intro i
    rw [show at4 (Z p) i.succ.succ = _ from seedFluxKomarLift_angular O X p i]
    unfold seedFluxKomarAngular
    change ⟪(X (C p)).2, O (stereoTangent i.succ.succ p)⟫_ℝ / sphereFactor p = _
    rw [hCut, hTan, hSphere, map_smul, real_inner_smul_right]
    ring
  · rw [hZ₀]
    have hd := flatRicci_d4_cutRead O hF 1
    rw [flatRicci_tangent_zero p 1 (Or.inr rfl), map_zero] at hd
    change d4 (fun q => F (C q)) 1 p = fderiv ℝ F (C p) ((0,1),0) at hd
    rw [hd, hCut, hDerF]
    let N : Angle := ⟨O (axis 0), mem_sphere_zero_iff_norm.mpr hAxis⟩
    exact (hAt.2 N).1
  · intro i
    rw [hZ₀]
    have hd := flatRicci_d4_cutRead O hF i.succ.succ
    have hDir : flatRicci_directions i.succ.succ = 0 := by fin_cases i <;> rfl
    rw [hDir, hTan, map_smul] at hd
    change d4 (fun q => F (C q)) i.succ.succ p =
      fderiv ℝ F (C p) (0, (2 : ℝ) • O (axis i.succ)) at hd
    rw [hd, hCut, show ((0 : QuotientPoint), (2 : ℝ) • O (axis i.succ)) =
      (2 : ℝ) • ((0 : QuotientPoint), O (axis i.succ)) by simp, map_smul, hDerF, smul_eq_mul]

end QG.Scalar.Laboratory
