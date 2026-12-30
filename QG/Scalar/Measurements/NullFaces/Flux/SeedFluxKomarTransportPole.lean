import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxPullJacobian
import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciGreen
import QG.Scalar.Measurements.NullFaces.Curvature.SeedStokesCurrent
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarTransport

/-! The clock–radial Komar density at a rotated stereographic pole. -/

noncomputable section
open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open QG.Canonical.Null (polarGauge)
open QG.Scalar.Geometry.Gauge
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base pole_coords stereo stereoChart stereoChart_smooth
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_chart_point flatRicci_rotation flatRicci_stereo_pole
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicci_chart_smooth from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private SeedDiamondRawInputs.seedRicciPhysicalPatch_open
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciGreen
open private seedFluxPull_stereo_jacobian seedFluxPull_rotation_orthogonal
  from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxPullJacobian

set_option autoImplicit false
set_option maxHeartbeats 1900000

/-- The two inverse Jacobians use the oriented quotient determinant.
Its magnitude cancels the corresponding factor of the full Jacobian. -/
theorem seedFluxKomarTransport_pole_component {q : QuotientPoint → QuotientPoint} {u r : ℝ}
    (hq : ContDiffAt ℝ 3 q (u,r)) (hρ : 0 < (q (u,r)).2)
    (hΔ : seedFluxQuotientDet q (u,r) < 0) (O : Space3 ≃ₗᵢ[ℝ] Space3) {K : Tensor}
    (hK : ∀ a b, K b a = -K a b) :
    let p := facePastArealPole u r
    let Y := flatRicci_chart q O
    let J := jacobian Y p
    (J.det ≠ 0) ∧
      -((|J.det| • (J⁻¹ * K * J⁻¹ᵀ)) 0 1) / 4 =
        (q (u,r)).2 ^ 2 * ∑ i : Axis, (O (axis 0)) i * K 0 i.succ := by
  intro p Y J
  let U := fderiv ℝ q (u,r) (1,0)
  let A := fderiv ℝ q (u,r) (0,1)
  let ρ := (q (u,r)).2
  let Δ := U.1 * A.2 - U.2 * A.1
  let B : Tensor := !![U.1,A.1,0,0; U.2,A.2,0,0; 0,0,2*ρ,0; 0,0,0,2*ρ]
  let R := matrixOf (flatRicci_rotation O)
  let N := Rᵀ * K * R
  let M := B⁻¹ * N * B⁻¹ᵀ
  have hJ : J = R * B := by
    have hp : base p = (u,r) := (pole_coords u r).1
    have hC := (flatRicci_rotation O).hasFDerivAt.comp p
      ((stereoChart_smooth (hp.symm ▸ hq)).differentiableAt (by norm_num)).hasFDerivAt
    change matrixOf (fderiv ℝ ((flatRicci_rotation O) ∘ stereoChart q) p) = _
    rw [hC.fderiv,matrixOf_comp]
    exact congrArg (R * ·) (seedFluxPull_stereo_jacobian hq)
  have hBdet : B.det = Δ * (2*ρ)^2 := by
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
    norm_num [B,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,Matrix.cons_val_three]
    dsimp only [Δ]
    ring
  have hBne : B.det ≠ 0 := by
    rw [hBdet]
    exact mul_ne_zero hΔ.ne (pow_ne_zero _ (mul_ne_zero (by norm_num) hρ.ne'))
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hBne
  have hOrth : Rᵀ * R = 1 := seedFluxPull_rotation_orthogonal O
  have hRdet : |R.det| = 1 := by
    have h := congrArg Matrix.det hOrth
    rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one,← pow_two] at h
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,h,one_pow])
  have hJne : J.det ≠ 0 := by
    have hRne : R.det ≠ 0 := by intro h; simp [h] at hRdet
    rw [hJ,Matrix.det_mul]
    exact mul_ne_zero hRne hBne
  refine ⟨hJne,?_⟩
  have hRinv : R⁻¹ = Rᵀ := Matrix.inv_eq_left_inv hOrth
  have hKskew : Kᵀ = -K := by ext i j; exact hK i j
  have hNskew : Nᵀ = -N := by
    simp only [N,Matrix.transpose_mul,Matrix.transpose_transpose,hKskew,
      Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  have hMskew : Mᵀ = -M := by
    simp only [M,Matrix.transpose_mul,Matrix.transpose_transpose,hNskew,
      Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  have hEntry (i j : Index) : M j i = -M i j :=
    congrArg (fun W : Tensor => W i j) hMskew
  have h00 : M 0 0 = 0 := by linarith [hEntry 0 0]
  have h11 : M 1 1 = 0 := by linarith [hEntry 1 1]
  have hInvert : B * M * Bᵀ = N := by
    simp only [M,Matrix.mul_assoc]
    rw [← Matrix.transpose_mul,Matrix.mul_nonsing_inv _ hBu,Matrix.transpose_one,
      Matrix.mul_one,← Matrix.mul_assoc B B⁻¹,Matrix.mul_nonsing_inv _ hBu,Matrix.one_mul]
  have hMinor : N 0 1 = Δ * M 0 1 := by
    calc
      _ = (B * M * Bᵀ) 0 1 := (congrArg (fun W : Tensor => W 0 1) hInvert).symm
      _ = _ := by
        simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four]
        norm_num [B,Matrix.cons_val_three,h00,h11,hEntry 0 1,Δ]
        ring
  have hCol (i : Index) : R i 0 = if i = 0 then 1 else 0 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [R,matrixOf_apply,flatRicci_rotation,unit4,at4]
  have hNormal : N 0 1 = ∑ i : Axis, (O (axis 0)) i * K 0 i.succ := by
    have hTime (j : Index) : (Rᵀ * K) 0 j = K 0 j := by
      rw [Matrix.mul_apply,Fin.sum_univ_succ]
      simp [Matrix.transpose_apply,hCol]
    change ((Rᵀ * K) * R) 0 1 = _
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    simp only [hTime,show R 0 1 = 0 from rfl,mul_zero,zero_add,
      show ∀ i : Axis, R i.succ 1 = (O (axis 0)) i from fun _ => rfl]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hTrans : (|J.det| • (J⁻¹ * K * J⁻¹ᵀ)) 0 1 = |B.det| * M 0 1 := by
    rw [hJ,Matrix.det_mul,abs_mul,hRdet,one_mul,Matrix.mul_inv_rev,hRinv,
      Matrix.transpose_mul,Matrix.transpose_transpose]
    simp only [Matrix.smul_apply,smul_eq_mul,M,N,Matrix.mul_assoc]
  have hAbs : |B.det| = (-4 * ρ ^ 2) * Δ := by
    rw [hBdet,abs_mul,abs_of_neg (show Δ < 0 from hΔ),abs_of_nonneg (sq_nonneg _)]
    ring
  rw [hTrans,hAbs,mul_assoc,← hMinor,hNormal]
  ring

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The physical normal contraction of the moved signed Green Komar cut
equals minus one quarter of the 01 density pulled to the stereographic pole. -/
theorem SeedDiamondRawInputs.signedGreen_komar_transport_pole
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v →
      ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) {r : ℝ}, (0,r) ∈ D.patch →
      let p := facePastArealPole 0 r
      let Y := flatRicci_chart D.q O
      ∀ {X Z : Four → Four}, ContDiffAt ℝ 1 X (Y p) → ContDiffAt ℝ 1 Z p →
      ((fun q => fderiv ℝ Y q (Z q)) =ᶠ[𝓝 p] X ∘ Y) →
      let K := Matrix.of (fun a b => faceKomarCutDensity c D.g D.field v X a b
        (radialMap D.q (0,r) (O (axis 0))));
      -(faceKomarCutDensity c (pullMetric Y D.g) (D.field ∘ Y)
        (pullMetric Y v.1,v.2 ∘ Y) Z 0 1 p) / 4 =
        (D.q (0,r)).2 ^ 2 * ∑ i : Axis, (O (axis 0)) i * K 0 i.succ := by
  intro D J R A hR hA ξ v hGauge O r ha p Y X Z hX hZ hLink K
  let S := seedRicciPhysicalPatch D
  let W := base ⁻¹' D.patch
  have hS : IsOpen S := SeedDiamondRawInputs.seedRicciPhysicalPatch_open P hχ hz
  have hW : IsOpen W := D.chart.1.preimage ((coordinate 0).prod (coordinate 1)).continuous
  have hp : base p = (0,r) := (pole_coords 0 r).1
  have hpW : p ∈ W := by
    change base p ∈ D.patch
    exact hp.symm ▸ ha
  have hY : ContDiffOn ℝ 2 Y W := fun w hw =>
    ((seedRicci_chart_smooth O ((D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds hw))).of_le
      (by norm_num)).contDiffWithinAt
  have hPoint : Y p = radialMap D.q (0,r) (O (axis 0)) := by
    rw [show Y p = _ from flatRicci_chart_point D.q O p,hp,
      show stereo p = axis 0 from flatRicci_stereo_pole _ _]
  have hn : ‖O (axis 0)‖ = 1 := by rw [O.norm_map]; simp [axis]
  have hpS : Y p ∈ S :=
    (P.seedRicciPhysicalPatch_geometry hχ hz (Y p)).mpr ⟨(0,r),ha,O (axis 0),hn,hPoint.symm⟩
  have hDate : (Y p).1 ∈ D.slab := by
    obtain ⟨a,ha',m,_,hm⟩ := (P.seedRicciPhysicalPatch_geometry hχ hz (Y p)).mp hpS
    have h := (show a ∈ P.U ×ˢ (P.S ∩ Ioi 0) from ha')
    rw [← hm]
    exact P.date a ⟨h.1,h.2.1⟩
  obtain ⟨hg,hφ,hSym,hvM,hvφ,hvSym,_⟩ := P.signedGreen_bondiEuler hχ hz hR hA hGauge
  have hRaw : (0,r) ∈ P.U ×ˢ (P.S ∩ Ioi 0) := ha
  have hRaw' : (0,r) ∈ P.U ×ˢ P.S := ⟨hRaw.1,hRaw.2.1⟩
  have hq : ContDiffAt ℝ 3 D.q (0,r) := (D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds ha)
  obtain ⟨hJ,hRead⟩ := seedFluxKomarTransport_pole_component hq
    (P.fields.orientation (0,r) hRaw' hRaw.2.2).1
    (P.seedFluxQuotientDet_neg hRaw' hRaw.2.2.le) O (K := K)
    (fun a b => faceKomarCutDensity_skew c D.g D.field v X a b _)
  have hCut := faceKomarCutDensity_pullMetric_on_abs c hW hS hpW hpS hY hg hvM hφ hvφ
    hSym hvSym hX hZ hLink hJ
    (QG.Scalar.Measurements.Stations.station_metric_det D (Y p) hDate)
  have h01 := congrArg (fun W : Tensor => W 0 1) hCut
  dsimp only [Matrix.of_apply] at h01
  rw [hPoint] at h01
  rw [h01]
  exact hRead

end QG.Scalar.Laboratory
