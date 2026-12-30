import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackTransportSpatial
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackBianchi
import QG.Scalar.Fields.Peierls.WaitEulerVariation

/-! The mixed pole row and reconstruction of the Cartesian Euler equation. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint)
open QG.Scalar.Geometry.Gauge (jacobian)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff traceAdjust)
open QG.Scalar.Measurements.Stations (seedMasterRayImage seedMasterRayImage_open)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base pole_coords from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedMaster_backTransport_pole SeedDiamondRawInputs.seedMaster_backTransport_chart
  SeedDiamondRawInputs.seedMaster_backTransport_variationSmooth
  SeedDiamondRawInputs.seedMaster_backTransport_det SeedDiamondRawInputs.seedMaster_backTransport_physical
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackTransportChart

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The areal Einstein residual is symmetric at each rotated pole. -/
theorem SeedDiamondRawInputs.seedMaster_backTransport_symm
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {U : Set QuotientPoint} (hU : IsOpen U) (hPatch : U ⊆ (P.realize hχ hz).patch)
    (v : Source) (hm : ContDiffOn ℝ ∞ v.1 (seedMasterRayImage P U))
    (hψ : ContDiffOn ℝ ∞ v.2 (seedMasterRayImage P U))
    (hms : ∀ q ∈ seedMasterRayImage P U, (v.1 q).IsSymm) :
    let D := P.realize hχ hz
    ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) (a : QuotientPoint), a ∈ U →
      (seedMasterBackResidual D v O (facePastArealPole a.1 a.2)).IsSymm := by
  intro D O a ha
  let p := facePastArealPole a.1 a.2
  have hb : base p = a := (pole_coords a.1 a.2).1
  have hp : base p ∈ U := hb.symm ▸ ha
  obtain ⟨hW, _, _⟩ := SeedDiamondRawInputs.seedMaster_backTransport_chart P hχ hz hU hPatch O
  obtain ⟨hM, hΨ, hMs⟩ := SeedDiamondRawInputs.seedMaster_backTransport_variationSmooth P hχ hz hU hPatch v hm hψ hms O
  exact (P.seedMaster_backBianchi hχ hz hW hp (hPatch hp) hM hΨ hMs).1.self_of_nhds

/-- The scalar wave equation and the spatial pole equations give the
time-radial Einstein equation at each rotated pole. -/
theorem SeedDiamondRawInputs.seedMaster_backTransport_radial
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {U : Set QuotientPoint} (hU : IsOpen U) (hPatch : U ⊆ (P.realize hχ hz).patch)
    (v : Source) (hm : ContDiffOn ℝ ∞ v.1 (seedMasterRayImage P U))
    (hψ : ContDiffOn ℝ ∞ v.2 (seedMasterRayImage P U))
    (hms : ∀ q ∈ seedMasterRayImage P U, (v.1 q).IsSymm) :
    let D := P.realize hχ hz
    (∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) (a : QuotientPoint), a ∈ U →
      ∀ i j : Index, i ≠ 0 → j ≠ 0 →
        seedMasterBackResidual D v O (facePastArealPole a.1 a.2) i j = 0) →
    (∀ q ∈ seedMasterRayImage P U, scalarWaveVariation D.g v.1 D.field v.2 q = 0) →
    ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) (a : QuotientPoint), a ∈ U →
      seedMasterBackResidual D v O (facePastArealPole a.1 a.2) 0 1 = 0 := by
  intro D hPole hWave O a ha
  let p := facePastArealPole a.1 a.2
  let W := base ⁻¹' U
  let Y := flatRicci_chart D.q O
  have hb : base p = a := (pole_coords a.1 a.2).1
  have hp : base p ∈ U := hb.symm ▸ ha
  obtain ⟨hW, hMap, _⟩ := SeedDiamondRawInputs.seedMaster_backTransport_chart P hχ hz hU hPatch O
  obtain ⟨hM, hΨ, hMs⟩ := SeedDiamondRawInputs.seedMaster_backTransport_variationSmooth P hχ hz hU hPatch v hm hψ hms O
  have hSpatial := P.seedMaster_backTransport_spatial hχ hz hU hPatch v hm hψ hms hPole
  have hWaveChart := (P.seedMaster_backTransport_pullback hχ hz hU hPatch v hm hψ hms O hp).2
    |>.trans (hWave (Y p) (hMap hp))
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ W := hW.mem_nhds hp
  exact P.seedMaster_backBianchi_radial hχ hz (hPatch ha) hW hp hM hΨ hMs hWaveChart
    (hNear.mono fun q hq => hSpatial O q hq)

/-- The spatial and temporal pole rows and the scalar wave equation
recover the homogeneous affine Euler derivative on the Cartesian rays. -/
theorem SeedDiamondRawInputs.seedMaster_backTransport_euler
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {U : Set QuotientPoint} (hU : IsOpen U) (hPatch : U ⊆ (P.realize hχ hz).patch)
    (v : Source) (hm : ContDiffOn ℝ ∞ v.1 (seedMasterRayImage P U))
    (hψ : ContDiffOn ℝ ∞ v.2 (seedMasterRayImage P U))
    (hms : ∀ q ∈ seedMasterRayImage P U, (v.1 q).IsSymm) :
    let D := P.realize hχ hz
    (∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) (a : QuotientPoint), a ∈ U →
      ∀ i j : Index, i ≠ 0 → j ≠ 0 →
        seedMasterBackResidual D v O (facePastArealPole a.1 a.2) i j = 0) →
    (∀ q ∈ seedMasterRayImage P U, scalarWaveVariation D.g v.1 D.field v.2 q = 0) →
    (∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) (a : QuotientPoint), a ∈ U →
      let p := facePastArealPole a.1 a.2
      seedMasterBackResidual D v O p 0 1 = 0 →
        ∀ j : Index, seedMasterBackResidual D v O p 0 j = 0) →
    ∀ q ∈ seedMasterRayImage P U,
      HasDerivAt (fun t : ℝ => fieldEq c (D.g + t • v.1) (D.field + t • v.2) q) 0 0 := by
  intro D hPole hWave hTime q hq
  obtain ⟨a, ha, n, hn, hqRay⟩ := (show ∃ a ∈ U, ∃ n : Space3, ‖n‖ = 1 ∧
    q = QG.ScalarModel.Null.radialMap P.q a n from hq)
  obtain ⟨O, _, hO⟩ := seedMaster_backTransport_pole hn
  let p := facePastArealPole a.1 a.2
  let Y := flatRicci_chart D.q O
  let J := jacobian Y p
  have hp : base p ∈ U := (pole_coords a.1 a.2).1.symm ▸ ha
  have hY : Y p = q := (hO D.q a).trans hqRay.symm
  have hRad := P.seedMaster_backTransport_radial hχ hz hU hPatch v hm hψ hms hPole hWave O a ha
  have hRow := hTime O a ha hRad
  have hSym := P.seedMaster_backTransport_symm hχ hz hU hPatch v hm hψ hms O a ha
  have hChart : seedMasterBackResidual D v O p = 0 := by
    ext i j
    rw [Matrix.zero_apply]
    by_cases hi : i = 0
    · simpa only [hi] using hRow j
    by_cases hj : j = 0
    · rw [hSym.apply j i, hj]
      exact hRow i
    exact hPole O a ha i j hi hj
  obtain ⟨_, hJ, hDet⟩ := SeedDiamondRawInputs.seedMaster_backTransport_det P hχ hz O (hPatch hp)
  have hDetQ : IsUnit (D.g q).det := hY ▸ hDet
  let T := Matrix.of (metricScalarRicciVariation c.gamma D.g v.1 D.field v.2 q)
  have hPull := (P.seedMaster_backTransport_pullback hχ hz hU hPatch v hm hψ hms O hp).1
  change seedMasterBackResidual D v O p =
    Jᵀ * Matrix.of (metricScalarRicciVariation c.gamma D.g v.1 D.field v.2 (Y p)) * J at hPull
  rw [hY, hChart] at hPull
  have hCong : Jᵀ * T * J = 0 := hPull.symm
  have hCancel : (J⁻¹)ᵀ * (Jᵀ * T * J) * J⁻¹ = T := by
    rw [← Matrix.mul_assoc (J⁻¹)ᵀ (Jᵀ * T) J,
      ← Matrix.mul_assoc (J⁻¹)ᵀ Jᵀ T, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ hJ, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_nonsing_inv_cancel_right _ _ hJ]
  have hT : T = 0 := by
    rw [hCong, Matrix.mul_zero, Matrix.zero_mul] at hCancel
    exact hCancel.symm
  have hS := seedMasterRayImage_open P hχ hz hU hPatch
  obtain ⟨hg, hφ, hField⟩ := SeedDiamondRawInputs.seedMaster_backTransport_physical P hχ hz hPatch
  have hNear := hS.mem_nhds hq
  have hRate := hasDerivAt_fieldEq_at_solution
    (contDiffAt_metric_iff.mp (hg.contDiffAt hNear))
    (contDiffAt_metric_iff.mp ((hm.of_le (by simp)).contDiffAt hNear))
    (hφ.contDiffAt hNear) ((hψ.of_le (by simp)).contDiffAt hNear) hDetQ
    (hField q hq).1 (hField q hq).2
  change HasDerivAt _ (raise (D.g q) ((-c.gamma⁻¹) • traceAdjust (D.g q) T),
    scalarWaveVariation D.g v.1 D.field v.2 q) (0 : ℝ) at hRate
  simpa [hT, hWave q hq, raise, traceAdjust, contract, show (0 : Tensor × ℝ) = (0, 0) from rfl] using hRate

end QG.Scalar.Laboratory
