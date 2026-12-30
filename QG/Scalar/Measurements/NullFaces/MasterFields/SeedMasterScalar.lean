import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScalarChart
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScalarComponents
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScalarQuotient

/-! The unprojected linearized characteristic scalar equation on the physical patch. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint movePoints radialMap)
open QG.Canonical.Null (Bondi polarGauge)
open QG.Scalar.Geometry.Gauge (coordinate pullMetric d4_mul)
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private base sphereFactor stereo stereo_norm stereoTangent dconst
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private pole_coords from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private basis_at_direction from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAxial
open private flatRicci_chart flatRicci_chart_point flatRicci_stereo_pole
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric seedRicci_chart_smooth SeedDiamondRawInputs.seedRicci_chart_bondi
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private seedMasterScalarCurrent_differentiableAt
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScalarCurrent
open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterScalarPole seedMasterScalarPole_smooth seedMasterScalarPole_d4_u
  seedMasterScalarPole_d4_r seedMasterScalar_angularSmooth seedMasterScalar_quotient_divergence
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScalarQuotient
open private flatRicci_sphereFactor_atPole from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciDoubleDivergence
open private flatRicci_fixedCovector_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciPoleNormalization
open private flatRicci_chartCut_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciChartJets

set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The moved scalar field satisfies the characteristic divergence equation
at every positive-radius point of the original open areal patch. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterScalar
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {a : QuotientPoint}, a ∈ D.patch → ∀ {n : Space3}, ‖n‖ = 1 →
        let ψ (q : QuotientPoint) := v.2 (radialMap D.q q n)
        let w (q : QuotientPoint) := seedRicciClock D v.1 (q,n)
        let ψSphere (y : Space3) := v.2 (radialMap D.q a y)
        let m (i : Axis) (y : Space3) := seedSphereShift D v.1 i (a,y)
        2 * a.2 * radialSliceDeriv (angularSliceDeriv (fun q => q.2 * ψ q)) a =
          radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv ψ q) a +
            D.k a * flatFaceSphereDiv (fun i => flatFaceSpherePartial ψSphere i) n +
            radialSliceDeriv (fun q => q.2 * w q * radialSliceDeriv D.φ q) a -
            radialSliceDeriv D.φ a * flatFaceSphereDiv m n := by
  intro D J R A hR hA ξ v hGauge hBondi a ha n hn ψ w ψSphere m
  obtain ⟨basis, hbasis⟩ := basis_at_direction n hn
  let E := EuclideanSpace.basisFun Axis ℝ
  let O := E.equiv basis (Equiv.refl Axis)
  have hO : O (axis 0) = n := by
    have hE : E 0 = axis 0 := by simp [E,axis]
    rw [← hE,show O (E 0) = basis 0 from OrthonormalBasis.equiv_apply_basis ..,hbasis]
  let p := seedMasterScalarPole a
  let Y := flatRicci_chart D.q O
  let G := seedRicciArealMetric D
  let K := pullMetric Y v.1
  let Φ := D.φ ∘ base
  let Ψ := v.2 ∘ Y
  let F := seedMasterScalarCurrent G K Φ Ψ
  let N (q : Four) := O (stereo q)
  let f (q : Four) := ψSphere (N q)
  let W (i : Index) (q : Four) := ∑ j : Axis, O (stereoTangent i q) j * m j (N q)
  let I (q : QuotientPoint) := q.2 * D.V q * radialSliceDeriv ψ q
  let C (q : QuotientPoint) := q.2 * w q * radialSliceDeriv D.φ q
  let F₀ (q : QuotientPoint) := -(q.2^2) * radialSliceDeriv ψ q
  let F₁ (q : QuotientPoint) := -(q.2^2) * angularSliceDeriv ψ q + I q + C q
  have hBase (b : QuotientPoint) : base (seedMasterScalarPole b) = b := (pole_coords b.1 b.2).1
  have hN (b : QuotientPoint) : N (seedMasterScalarPole b) = n := by
    rw [show N (seedMasterScalarPole b) = O (stereo (facePastArealPole b.1 b.2)) from rfl,
      flatRicci_stereo_pole, hO]
  have hp : base p = a := hBase a
  have hpn : N p = n := hN a
  have hpa : base p ∈ D.patch := hp.symm ▸ ha
  have hUnit (q : Four) : ‖N q‖ = 1 := by simpa only [N,LinearIsometryEquiv.norm_map] using stereo_norm q
  have hNear : ∀ᶠ q in 𝓝 p, base q ∈ D.patch :=
    ((coordinate 0).prod (coordinate 1)).continuous.continuousAt (D.chart.1.mem_nhds hpa)
  have hReg := P.seedSphere_signed_regular hχ hz hR hA hGauge
  have hV (b : QuotientPoint) (hb : b ∈ D.patch) := P.seedSphere_V_contDiffAt hχ hz b hb 2
  have hΨ (q : Four) (hq : base q ∈ D.patch) : ContDiffAt ℝ 3 Ψ q := by
    have hY : ContDiffAt ℝ 3 Y q := seedRicci_chart_smooth O
      ((D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds hq))
    have h := (hReg (base q) hq (N q) (hUnit q) 3).2.1
    rw [← show Y q = radialMap D.q (base q) (N q) from flatRicci_chart_point D.q O q] at h
    exact h.comp q hY
  have hPhi (b : QuotientPoint) (hb : b ∈ D.patch) : ContDiffAt ℝ 3 D.φ b :=
    (D.chart.2.2.1 3).2.2.contDiffAt (D.chart.1.mem_nhds hb)
  have hΦp : ContDiffAt ℝ 3 Φ p :=
    (hPhi (base p) hpa).comp p ((coordinate 0).prod (coordinate 1)).contDiff.contDiffAt
  obtain ⟨hG,hK,_,_,_⟩ := P.signedGreen_seedRicci_chart hχ hz hR hA hGauge hBondi O hpa
  have hKSym : ∀ᶠ q in 𝓝 p, (K q).IsSymm := by
    filter_upwards [hNear] with q hq
    have hSym : (v.1 (Y q)).IsSymm :=
      (show Y q = radialMap D.q (base q) (N q) from flatRicci_chart_point D.q O q).symm ▸
        (hReg (base q) hq (N q) (hUnit q) 1).2.2
    exact (SeedDiamondRawInputs.seedRicci_chart_bondi P hχ hz O v.1 hq hBondi hSym).1
  have hGSym (q : Four) : (G q).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hComp (q : Four) (hq : base q ∈ D.patch) :=
    P.signedGreen_seedMasterScalarComponents hχ hz hR hA hGauge hBondi O hq
  have hDet : (G p).det < 0 := (hComp p hpa).1
  obtain ⟨hBox,hWave⟩ := P.signedGreen_seedMasterScalarChart hχ hz hR hA hGauge O hpa
  have hDiv := seedMasterScalarCurrent_divergence hG hK hΦp (hΨ p hpa)
    hDet (.of_forall hGSym) hKSym hBox hWave
  change (∑ i : Index, d4 (F i) i p) = 0 at hDiv
  have hFD (i : Index) : DifferentiableAt ℝ (F i) p :=
    seedMasterScalarCurrent_differentiableAt hG hK hΦp (hΨ p hpa) hDet i
  have hΨray : Ψ ∘ seedMasterScalarPole = ψ := by
    funext b
    change v.2 (Y (seedMasterScalarPole b)) = _
    rw [show Y (seedMasterScalarPole b) = radialMap D.q (base (seedMasterScalarPole b))
      (N (seedMasterScalarPole b)) from flatRicci_chart_point D.q O _,
      hBase, hN]
  have hψ : ContDiffAt ℝ 2 ψ a := by
    rw [← hΨray]
    exact ((hΨ p hpa).of_le (by norm_num)).comp a
      (seedMasterScalarPole_smooth.contDiffAt.of_le (by simp))
  have hFields (y : Space3) (hy : ‖y‖ = 1) :=
    seedSphere_fields_contDiffAt D v.1 (p := (a,y)) (k := 2) ha (hReg a ha y hy 2).1 (hV a ha)
  have hw : ContDiffAt ℝ 2 w a :=
    ((hFields n hn).2.1).comp a (contDiffAt_id.prodMk contDiffAt_const)
  have hm (i : Axis) : ContDiffAt ℝ 2 (m i) n :=
    ((hFields n hn).2.2 i).comp n (contDiffAt_const.prodMk contDiffAt_id)
  have hI : ContDiffAt ℝ 1 I a :=
    (contDiffAt_snd.mul ((hV a ha).of_le (by norm_num))).mul
      (radialSliceDeriv_contDiffAt (m := 1) hψ)
  have hC : ContDiffAt ℝ 1 C a :=
    (contDiffAt_snd.mul (hw.of_le (by norm_num))).mul
      (radialSliceDeriv_contDiffAt (m := 1) ((hPhi a ha).of_le (by norm_num)))
  have haNear : ∀ᶠ b in 𝓝 a, b ∈ D.patch := D.chart.1.mem_nhds ha
  have hFlux (b : QuotientPoint) (hb : b ∈ D.patch) :
      F 0 (seedMasterScalarPole b) = 4 * F₀ b ∧ F 1 (seedMasterScalarPole b) = 4 * F₁ b := by
    let q := seedMasterScalarPole b
    have hq : base q ∈ D.patch := (hBase b).symm ▸ hb
    have hψu := seedMasterScalarPole_d4_u ((hΨ q hq).differentiableAt (by norm_num))
    have hψr := seedMasterScalarPole_d4_r ((hΨ q hq).differentiableAt (by norm_num))
    rw [hΨray] at hψu hψr
    have h0 := (hComp q hq).2 0
    have h1 := (hComp q hq).2 1
    have hFq : sphereFactor q = 4 := (flatRicci_sphereFactor_atPole b.1 b.2).1
    have hCut : flatRicciChartCut O q = (b,n) := Prod.ext (hBase b) (hN b)
    change F 0 q = -((base q).2^2 * sphereFactor q) * d4 Ψ 1 q at h0
    change F 1 q = -((base q).2^2*sphereFactor q) * d4 Ψ 0 q +
      (base q).2 * D.V (base q) * sphereFactor q * d4 Ψ 1 q +
      (base q).2 * seedRicciClock D v.1 (flatRicciChartCut O q) * sphereFactor q *
        radialSliceDeriv D.φ (base q) at h1
    rw [hBase b,hFq,hψr] at h0
    rw [hBase b,hFq,hCut,hψu,hψr] at h1
    dsimp only [F₀,F₁,I,C]
    constructor
    · rw [h0]
      ring
    · rw [h1]
      ring
  have hUD : d4 (F 0) 0 p = 4 * angularSliceDeriv F₀ a := by
    rw [seedMasterScalarPole_d4_u (hFD 0)]
    have hLine : Tendsto (fun u : ℝ => (u,a.2)) (𝓝 a.1) (𝓝 a) :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hNear' : (F 0 ∘ seedMasterScalarPole) =ᶠ[𝓝 a] fun b => 4 * F₀ b :=
      haNear.mono fun b hb => (hFlux b hb).1
    change deriv ((F 0 ∘ seedMasterScalarPole) ∘ fun u => (u,a.2)) a.1 = _
    rw [(hNear'.comp_tendsto hLine).deriv_eq]
    change deriv (fun u => 4 * F₀ (u,a.2)) a.1 = _
    exact deriv_const_mul_field 4
  have hRD : d4 (F 1) 1 p = 4 * radialSliceDeriv F₁ a := by
    rw [seedMasterScalarPole_d4_r (hFD 1)]
    have hLine : Tendsto (fun s : ℝ => (a.1,s)) (𝓝 a.2) (𝓝 a) :=
      (continuous_const.prodMk continuous_id).continuousAt
    have hNear' : (F 1 ∘ seedMasterScalarPole) =ᶠ[𝓝 a] fun b => 4 * F₁ b :=
      haNear.mono fun b hb => (hFlux b hb).2
    change deriv ((F 1 ∘ seedMasterScalarPole) ∘ fun s => (a.1,s)) a.2 = _
    rw [(hNear'.comp_tendsto hLine).deriv_eq]
    change deriv (fun s => 4 * F₁ (a.1,s)) a.2 = _
    exact deriv_const_mul_field 4
  have hψSphere (y : Space3) (hy : ‖y‖ = 1) : ContDiffAt ℝ 2 ψSphere y := by
    have hMap : ContDiffAt ℝ 2 (radialMap D.q a) y :=
      contDiffAt_const.prodMk (contDiffAt_id.const_smul (D.q a).2)
    exact (hReg a ha y hy 2).2.1.comp y hMap
  have hf (q : Four) : ContDiffAt ℝ 2 f q :=
    (hψSphere (N q) (hUnit q)).comp q (flatRicci_chartCut_contDiffAt O q).snd
  have hmAt (i : Axis) : ContDiffAt ℝ 2 (m i) (O (stereo p)) :=
    (show O (stereo p) = n from hpn).symm ▸ hm i
  have hW (i : Index) : ContDiffAt ℝ 2 (W i) p :=
    flatRicci_fixedCovector_contDiffAt O (m := m) le_rfl hmAt i
  have hAD (i : Index) (hi : i = 2 ∨ i = 3) :
      d4 (F i) i p = D.k a * d4 (d4 f i) i p - radialSliceDeriv D.φ a * d4 (W i) i p := by
    have hfD := differentiableAt_d4 (hf p) i
    have hWD := (hW i).differentiableAt two_ne_zero
    have hC : ∀ q, base q = base p → F i q =
        D.k a * d4 f i q - W i q * radialSliceDeriv D.φ a := by
      intro q hq
      have hqa := hq.trans hp
      have hqd : base q ∈ D.patch := hqa.symm ▸ ha
      have hψd := flatRicci_d4_angular_congr i hi ((hΨ q hqd).differentiableAt (by norm_num))
        ((hf q).differentiableAt two_ne_zero) (fun q' hq' => by
          change v.2 (Y q') = _
          rw [show Y q' = radialMap D.q (base q') (N q') from flatRicci_chart_point D.q O q',
            hq'.trans hqa])
      have hU : flatRicciCovectorChart O (seedSphereShift D v.1) i q = W i q := by
        simp only [flatRicciCovectorChart,flatRicciChartCut,W,N,hqa,m]
      have h := (hComp q hqd).2 i
      rcases hi with rfl | rfl
      · change F 2 q = D.k (base q) * d4 Ψ 2 q -
          flatRicciCovectorChart O (seedSphereShift D v.1) 2 q * radialSliceDeriv D.φ (base q) at h
        rwa [hU,hqa,hψd] at h
      · change F 3 q = D.k (base q) * d4 Ψ 3 q -
          flatRicciCovectorChart O (seedSphereShift D v.1) 3 q * radialSliceDeriv D.φ (base q) at h
        rwa [hU,hqa,hψd] at h
    rw [flatRicci_d4_angular_congr i hi (hFD i)
      ((hfD.const_mul _).sub (hWD.mul_const _)) hC]
    change fderiv ℝ (fun q => D.k a * d4 f i q - W i q * radialSliceDeriv D.φ a) p (unit4 i) = _
    rw [fderiv_fun_sub (hfD.const_mul _) (hWD.mul_const _), _root_.sub_apply]
    change d4 (fun q => D.k a * d4 f i q) i p -
      d4 (fun q => W i q * radialSliceDeriv D.φ a) i p = _
    rw [d4_mul (differentiableAt_const _) hfD,d4_mul hWD (differentiableAt_const _),dconst,dconst]
    ring
  have hFactor : sphereFactor p = 4 := (flatRicci_sphereFactor_atPole a.1 a.2).1
  have hLap := flatRicci_laplacian_of_stereo p O (fun q => hψSphere (N q) (hUnit q))
  change sphereFactor p * flatFaceSphereDiv (fun i => flatFaceSpherePartial ψSphere i) (N p) =
    d4 (d4 f 2) 2 p + d4 (d4 f 3) 3 p at hLap
  rw [hFactor,hpn] at hLap
  let mvec (y : Space3) : Space3 := WithLp.toLp 2 (fun i : Axis => m i y)
  have hmD : DifferentiableAt ℝ mvec (N p) := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.differentiableAt.comp (N p)
    exact differentiableAt_pi.mpr fun i => hpn.symm ▸ (hm i).differentiableAt two_ne_zero
  have hmT : ⟪N p,mvec (N p)⟫_ℝ = 0 := by
    rw [hpn,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simpa only [star_trivial,mvec,m,mul_comm] using seedSphere_shift_normal D v.1 a hn
  have hShift := flatRicciSphereDiv_of_stereo p O hmD hmT
  have hShift' : 4 * flatFaceSphereDiv m n = d4 (W 2) 2 p + d4 (W 3) 3 p := by
    have hInner (j : Index) : (fun q : Four => ⟪mvec (N q),O (stereoTangent j q)⟫_ℝ) = W j := by
      funext q
      rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
      simp only [star_trivial,mvec,W]
    change sphereFactor p * flatFaceSphereDiv m (N p) =
      d4 (fun q => ⟪mvec (N q),O (stereoTangent 2 q)⟫_ℝ) 2 p +
        d4 (fun q => ⟪mvec (N q),O (stereoTangent 3 q)⟫_ℝ) 3 p at hShift
    rwa [hFactor,hpn,hInner,hInner] at hShift
  rw [Fin.sum_univ_four,hUD,hRD,hAD 2 (Or.inl rfl),hAD 3 (Or.inr rfl)] at hDiv
  have hQR := seedMasterScalar_quotient_divergence hψ hI.differentiableAt_one hC.differentiableAt_one
  change angularSliceDeriv F₀ a + radialSliceDeriv F₁ a = _ at hQR
  change _ = radialSliceDeriv I a + _ + radialSliceDeriv C a - _
  linear_combination -hDiv / 4 + hQR - D.k a * hLap / 4 +
    radialSliceDeriv D.φ a * hShift' / 4

end QG.Scalar.Laboratory
