import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarChart
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedClockSphere

/-! Angular and radial contractions of the actual moved shift at the Komar rim. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint movePoints polarFrame radialMap)
open QG.Canonical.Null (polarGauge)
open QG.Scalar.Geometry.Gauge (coordinate matrixD matrixD_apply pullMetric pullMetric_eq)
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private base dneg pole_coords sphereFactor stereo stereoTangent
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_chart_point flatRicci_directions flatRicci_stereo_pole
  flatRicci_tangent_zero from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private flatRicci_sphereFactor_atPole from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciDoubleDivergence
open private flatRicci_fixedCovector_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciPoleNormalization
open private flatRicci_chartCovector_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciChartJets
open private flatRicci_d4_congr from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadiusFactors
open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private flatRicci_screenSum from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciScalarDivergence
open private seedBondiUnit_eq from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiParametrization

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem seedFluxKomarAngular_inner (u v : Space3) :
    ⟪u,v⟫_ℝ = ∑ i : Axis, u i * v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, mul_comm]

private theorem seedFluxKomarAngular_pair (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (u v : Space3) (hv : ⟪O (axis 0),v⟫_ℝ = 0) :
    ⟪u,O (axis 1)⟫_ℝ * ⟪v,O (axis 1)⟫_ℝ +
      ⟪u,O (axis 2)⟫_ℝ * ⟪v,O (axis 2)⟫_ℝ = ∑ i : Axis, u i * v i := by
  let E := (EuclideanSpace.basisFun Axis ℝ).map O
  have hE (i : Axis) : E i = O (axis i) := by
    rw [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]
    rfl
  have h := E.sum_repr' v
  rw [Fin.sum_univ_three, hE, hE, hE, hv, zero_smul, zero_add] at h
  have hPair := congrArg (fun w : Space3 => ⟪u,w⟫_ℝ) h
  simpa only [inner_add_right, real_inner_smul_right, real_inner_comm (O (axis 1)) v,
    real_inner_comm (O (axis 2)) v, mul_comm, ← seedFluxKomarAngular_inner] using hPair

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The first pulled metric entries entering the rim charge, evaluated with
the angular components of the physical chart lift. -/
theorem SeedDiamondRawInputs.signedGreen_seedFluxKomarAngular
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {η : Four → Four},
      let v := movePoints D.g D.field (A-R) η
      polarGauge D.q D.patch η v →
      ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) (ξ Z : Four → Four),
        let r := D.rim
        let n := O (axis 0)
        let a : FlatFaceRayPoint := ((0,r),n)
        let p := facePastArealPole 0 r
        let X := P.polarLieCoordinate ξ
        let α (y : Space3) := (X ((0,r),y)).1.1
        let K := pullMetric (flatRicci_chart D.q O) v.1
        let m := seedSphereShift D v.1
        ContDiffAt ℝ 1 ξ (radialMap D.q a.1 a.2) →
        (∀ i : Fin 2, at4 (Z p) i.succ.succ = ⟪(X a).2, O (axis i.succ)⟫_ℝ / 2) →
        (∀ i : Fin 2, d4 (fun q => at4 (Z q) 0) i.succ.succ p =
          2 * ((fderiv ℝ X a (0,O (axis i.succ))).1.1)) →
          (matrixD K 2 p 0 2 + matrixD K 3 p 0 3) / 4 =
            -flatFaceSphereDiv (fun i y => m i ((0,r),y)) n ∧
          (K p 0 2 * d4 (fun q => at4 (Z q) 0) 2 p +
            K p 0 3 * d4 (fun q => at4 (Z q) 0) 3 p) / 4 =
            -(∑ i : Axis, m i a * flatFaceSpherePartial α i n) ∧
          (2*K p 0 2/r - matrixD K 1 p 0 2) * at4 (Z p) 2 +
            (2*K p 0 3/r - matrixD K 1 p 0 3) * at4 (Z p) 3 =
            ∑ i : Axis, (flatRicciCutDerivative (m i) a - 2*m i a/r) * (X a).2 i ∧
          K p 0 0 = metricPair (v.1 (radialMap D.q a.1 a.2))
            (polarFrame D.q a.1 a.2 (1,0) 0) (polarFrame D.q a.1 a.2 (1,0) 0) ∧
          K p 0 1 = -D.k a.1 * seedRicciLapse D v.1 a := by
  intro D J R A hR hA η v hGauge O ξ Z r n a p X α K m hξ hZ hZd
  let N (q : Four) := O (stereo q)
  let t (j : Index) (q : Four) := O (stereoTangent j q)
  let m' (i : Axis) := flatRicciCutDerivative (m i)
  let M (y : Space3) : Space3 := WithLp.toLp 2 (fun i : Axis => m i ((0,r),y))
  let F (j : Index) (q : Four) := ⟪M (N q),t j q⟫_ℝ
  let G : Space3 := WithLp.toLp 2 (fun i : Axis => flatFaceSpherePartial α i n)
  let W : Space3 := WithLp.toLp 2 (fun i : Axis => m' i a - 2*m i a/r)
  have hBase : base p = a.1 := (pole_coords 0 r).1
  have hN : N p = n := by simp only [N, p, flatRicci_stereo_pole, n]
  have hC : flatRicciChartCut O p = a := by
    change (base p,N p) = a
    rw [hBase,hN]
  have hPatch : a.1 ∈ D.patch :=
    ⟨P.zero_u, P.arc ⟨P.rim_pos.le, le_rfl⟩, P.rim_pos⟩
  have hPatch₀ : base p ∈ D.patch := hBase.symm ▸ hPatch
  have hNear : ∀ᶠ q in 𝓝 p, base q ∈ D.patch :=
    ((coordinate 0).prod (coordinate 1)).continuous.continuousAt (D.chart.1.mem_nhds hPatch₀)
  have hn : ‖n‖ = 1 := by simp [n, axis]
  have hn₀ : n ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hV := P.seedSphere_V_contDiffAt hχ hz a.1 hPatch 1
  have hReg := (P.seedSphere_signed_regular hχ hz hR hA hGauge a.1 hPatch n hn 1).1
  have hm : ∀ i : Axis, ContDiffAt ℝ 1 (m i) a :=
    (seedSphere_fields_contDiffAt D v.1 hPatch hReg hV).2.2
  have hmn (i : Axis) : ContDiffAt ℝ 1 (fun y : Space3 => m i ((0,r),y)) n :=
    (hm i).comp n (contDiffAt_const.prodMk contDiffAt_id)
  have hM : DifferentiableAt ℝ M n := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.differentiableAt.comp n
    exact differentiableAt_pi.mpr fun i => (hmn i).differentiableAt_one
  have hMO : ⟪n,M n⟫_ℝ = 0 :=
    (seedFluxKomarAngular_inner n (M n)).trans (seedSphere_shift_normal D v.1 a.1 hn)
  have hX : ContDiffAt ℝ 1 X a := by
    have hξ' : ContDiffAt ℝ 1 ξ (seedBondiParametrize P.q a) := by
      change ContDiffAt ℝ 1 ξ (radialMap D.q a.1 (seedBondiUnit n))
      rw [seedBondiUnit_eq hn]
      exact hξ
    exact P.polarLieCoordinate_smooth ⟨hPatch.1,hPatch.2.1⟩ hPatch.2.2 hn₀ 1 hξ'
  have hXO : ⟪n,(X a).2⟫_ℝ = 0 := by
    simpa only [a, X, seedBondiUnit_eq hn] using
      P.polarLieCoordinate_tangent ⟨hPatch.1,hPatch.2.1⟩ hPatch.2.2 hn₀ ξ
  have hSide (i : Fin 2) : i.succ.succ = (2 : Index) ∨ i.succ.succ = 3 := by
    fin_cases i <;> decide
  have hLeg (i : Fin 2) : t i.succ.succ p = (2 : ℝ) • O (axis i.succ) := by
    fin_cases i <;> norm_num [t, p, flatRicci_stereoTangent_atPole, map_smul]
  have hRead (j : Index) (hj : j = 2 ∨ j = 3) :
      (fun q => K q 0 j) =ᶠ[𝓝 p] fun q => -flatRicciCovectorChart O m j q :=
    hNear.mono fun q hq => (seedSphere_chart_fields D v.1 O hq).2.1 j hj
  have hValue (i : Fin 2) :
      K p 0 i.succ.succ = -2 * ⟪M n,O (axis i.succ)⟫_ℝ := by
    rw [(hRead _ (hSide i)).eq_of_nhds]
    have h := seedFluxKomarAngular_inner (M n) (t i.succ.succ p)
    change ⟪M n,t i.succ.succ p⟫_ℝ =
      ∑ k : Axis, m k a * t i.succ.succ p k at h
    rw [hLeg, real_inner_smul_right] at h
    simp only [flatRicciCovectorChart, hC]
    change -(∑ k : Axis, t i.succ.succ p k * m k a) = _
    rw [hLeg]
    simpa only [mul_comm, neg_mul] using congrArg Neg.neg h.symm
  have hAngular (j : Index) (hj : j = 2 ∨ j = 3) :
      matrixD K j p 0 j = -d4 (F j) j p := by
    rw [matrixD_apply, flatRicci_d4_congr (hRead j hj) j, dneg]
    congr 1
    have hCov := flatRicci_chartCovector_contDiffAt O (k := 1) (by norm_num)
      (fun i => hC.symm ▸ hm i) j
    have hFixed := flatRicci_fixedCovector_contDiffAt O (k := 1) (by norm_num)
      (m := fun i y => m i ((0,r),y)) (fun i => hN.symm ▸ hmn i) j
    have hEq : F j = fun q => ∑ i : Axis, t j q i * m i ((0,r), N q) := by
      funext q
      rw [show F j q = _ from seedFluxKomarAngular_inner (M (N q)) (t j q)]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hEq]
    refine flatRicci_d4_angular_congr j hj hCov.differentiableAt_one hFixed.differentiableAt_one
      fun q hq => ?_
    simp only [flatRicciCovectorChart, flatRicciChartCut, hq.trans hBase, a, t, N]
  have hDiv : 4 * flatFaceSphereDiv (fun i y => m i ((0,r),y)) n = d4 (F 2) 2 p + d4 (F 3) 3 p := by
    have hMv : DifferentiableAt ℝ M (N p) := hN.symm ▸ hM
    have hMOv : ⟪N p,M (N p)⟫_ℝ = 0 := by rw [hN]; exact hMO
    have h := flatRicciSphereDiv_of_stereo p O hMv hMOv
    change sphereFactor p * flatFaceSphereDiv (fun i y => m i ((0,r),y)) (N p) =
      d4 (F 2) 2 p + d4 (F 3) 3 p at h
    rwa [hN, (flatRicci_sphereFactor_atPole 0 r).1] at h
  have hα (w : Space3) : fderiv ℝ α n w = ((fderiv ℝ X a (0,w)).1.1) := by
    let L := ContinuousLinearMap.inr ℝ QuotientPoint Space3
    have hLine : HasFDerivAt (fun y : Space3 => ((0,r),y)) L n :=
      (hasFDerivAt_const (0,r) n).prodMk (hasFDerivAt_id n)
    have h := (hX.differentiableAt_one.hasFDerivAt.fst.fst.comp n hLine).fderiv
    rw [show fderiv ℝ α n = _ from h]
    rfl
  have hGrad (i : Fin 2) : ((fderiv ℝ X a (0, O (axis i.succ))).1.1) =
      ⟪G,O (axis i.succ)⟫_ℝ := by
    have hO : ⟪n,O (axis i.succ)⟫_ℝ = 0 := by
      rw [show n = O (axis 0) from rfl, O.inner_map_map]
      fin_cases i <;> simp [axis, EuclideanSpace.inner_single_right]
    rw [← hα, seedFluxKomarAngular_inner]
    simp_rw [show ∀ k : Axis, G k = flatFaceSpherePartial α k n from fun _ => rfl,
      mul_comm (flatFaceSpherePartial α _ n), flatFaceSpherePartial_apply_screen,
      ← smul_eq_mul, ← map_smul, ← map_sum, flatRicci_screenSum, hO, zero_smul, sub_zero]
  have hG : ⟪n,G⟫_ℝ = 0 :=
    (seedFluxKomarAngular_inner n G).trans (flatRicci_gradient_normal (f := α) hn)
  have hRadial (i : Fin 2) :
      matrixD K 1 p 0 i.succ.succ =
        -2 * ∑ k : Axis, O (axis i.succ) k * m' k a := by
    rw [matrixD_apply, flatRicci_d4_congr (hRead _ (hSide i)) 1, dneg,
      flatRicci_d4_chartCovector_radial O (fun k => (hC.symm ▸ hm k).differentiableAt_one)]
    simp only [flatRicciCovectorChart, hC]
    change -(∑ k : Axis, t i.succ.succ p k * m' k a) = _
    rw [hLeg, Finset.mul_sum]
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hWeight (i : Fin 2) :
      2*K p 0 i.succ.succ/r - matrixD K 1 p 0 i.succ.succ =
        2 * ⟪W,O (axis i.succ)⟫_ℝ := by
    rw [hValue, hRadial, seedFluxKomarAngular_inner, seedFluxKomarAngular_inner, Finset.mul_sum]
    simp only [W, M, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hVal₂ := hValue 0
  have hVal₃ := hValue 1
  have hGrad₂ := (hZd 0).trans (congrArg (fun t : ℝ => 2*t) (hGrad 0))
  have hGrad₃ := (hZd 1).trans (congrArg (fun t : ℝ => 2*t) (hGrad 1))
  have hWeight₂ := hWeight 0
  have hWeight₃ := hWeight 1
  have hZ₂ := hZ 0
  have hZ₃ := hZ 1
  change K p 0 2 = -2 * ⟪M n,O (axis 1)⟫_ℝ at hVal₂
  change K p 0 3 = -2 * ⟪M n,O (axis 2)⟫_ℝ at hVal₃
  change d4 (fun q => at4 (Z q) 0) 2 p = 2 * ⟪G,O (axis 1)⟫_ℝ at hGrad₂
  change d4 (fun q => at4 (Z q) 0) 3 p = 2 * ⟪G,O (axis 2)⟫_ℝ at hGrad₃
  change 2*K p 0 2/r - matrixD K 1 p 0 2 = 2 * ⟪W,O (axis 1)⟫_ℝ at hWeight₂
  change 2*K p 0 3/r - matrixD K 1 p 0 3 = 2 * ⟪W,O (axis 2)⟫_ℝ at hWeight₃
  change at4 (Z p) 2 = ⟪(X a).2,O (axis 1)⟫_ℝ / 2 at hZ₂
  change at4 (Z p) 3 = ⟪(X a).2,O (axis 2)⟫_ℝ / 2 at hZ₃
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hAngular 2 (Or.inl rfl), hAngular 3 (Or.inr rfl)]
    linarith only [hDiv]
  · rw [hVal₂, hVal₃, hGrad₂, hGrad₃]
    have h := seedFluxKomarAngular_pair O (M n) G hG
    change _ = (∑ i : Axis, m i a * flatFaceSpherePartial α i n) at h
    linear_combination -h
  · rw [hWeight₂, hWeight₃, hZ₂, hZ₃]
    have h := seedFluxKomarAngular_pair O W (X a).2 hXO
    change _ = (∑ i : Axis, (m' i a - 2*m i a/r) * (X a).2 i) at h
    linear_combination h
  · have hY := flatRicci_chart_point D.q O p
    have hFrame := seedRicci_chart_derivative O
      ((D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds hPatch₀)) 0
    rw [flatRicci_tangent_zero p 0 (Or.inl rfl), map_zero] at hFrame
    change pullMetric (flatRicci_chart D.q O) v.1 p 0 0 = _
    rw [pullMetric_eq, Matrix.of_apply, hFrame, hY, hBase,
      show O (stereo p) = a.2 from hN]
    rfl
  · have h := (seedSphere_chart_fields D v.1 O hPatch₀).1
    rw [hBase, hC] at h
    exact h

end QG.Scalar.Laboratory
