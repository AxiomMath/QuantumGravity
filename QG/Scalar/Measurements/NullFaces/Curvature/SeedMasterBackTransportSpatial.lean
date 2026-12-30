import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackTransportChart

/-! Transport of the spatial equations from the rotated poles to all chart points. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap)
open QG.Scalar.Geometry.Gauge (jacobian matrixOf_apply pullMetric pullTensor_entry)
open QG.Scalar.Measurements.Stations (seedMasterRayImage)
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base stereo stereo_norm pole_coords stereoTangent
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_chart_point flatRicci_tangent_zero flatRicci_stereo_pole
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private seedMaster_backTransport_pole SeedDiamondRawInputs.seedMaster_backTransport_det
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackTransportChart

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The spatial columns in any two charts on the same ray span the same
hyperplane, the metric orthogonal complement of the common radial column. -/
private theorem SeedDiamondRawInputs.seedMaster_backTransport_clockRow
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (O R : Space3 ≃ₗᵢ[ℝ] Space3) {p q : Four}
    (hp : base p ∈ (P.realize hχ hz).patch)
    (ha : base q = base p) (hn : R (stereo q) = O (stereo p)) :
    let D := P.realize hχ hz
    let J := jacobian (flatRicci_chart D.q O) p
    let K := jacobian (flatRicci_chart D.q R) q
    ∀ i : Index, i ≠ 0 → (K⁻¹ * J) 0 i = 0 := by
  intro D J K i hi
  let A := K⁻¹ * J
  let g := D.g (flatRicci_chart D.q O p)
  have hq : base q ∈ D.patch := ha.symm ▸ hp
  have hK := (SeedDiamondRawInputs.seedMaster_backTransport_det P hχ hz R hq).2.1
  have hKA : K * A = J := by
    rw [show A = K⁻¹ * J from rfl, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hK, Matrix.one_mul]
  have hPoint : flatRicci_chart D.q R q = flatRicci_chart D.q O p := by
    rw [flatRicci_chart_point, flatRicci_chart_point, ha, hn]
  have hJg : Jᵀ * g * J = seedRicciArealMetric D p :=
    P.seedRicci_chart_metric hχ hz O hp
  have hKg : Kᵀ * g * K = seedRicciArealMetric D q := by
    rw [show g = D.g (flatRicci_chart D.q R q) from congrArg D.g hPoint.symm]
    exact P.seedRicci_chart_metric hχ hz R hq
  have hCol (l : Index) : K l 1 = J l 1 := by
    dsimp only [K, J, jacobian, matrixOf_apply]
    rw [seedRicci_chart_derivative R ((D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds hq)),
      seedRicci_chart_derivative O ((D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds hp))]
    simp only [flatRicci_tangent_zero q 1 (Or.inr rfl), flatRicci_tangent_zero p 1 (Or.inr rfl),
      map_zero, ha, hn]
  have hRow : (seedRicciArealMetric D q * A) 1 i = seedRicciArealMetric D p 1 i := by
    rw [← hKg, Matrix.mul_assoc, hKA, ← hJg]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hCol]
  have hL : (seedRicciArealMetric D q * A) 1 i = (-D.k (base q)) * A 0 i := by
    simp [Matrix.mul_apply, Fin.sum_univ_four, seedRicciArealMetric, facePastArealMetric]
  have hR : seedRicciArealMetric D p 1 i = 0 := by
    fin_cases i <;> simp_all [seedRicciArealMetric, facePastArealMetric]
  exact (mul_eq_zero.mp (hL.symm.trans (hRow.trans hR))).resolve_left
    (neg_ne_zero.mpr (D.chart.2.2.2 _ hq).1.ne')

/-- Vanishing of the spatial residual at every rotated pole gives its
vanishing at every point of every rotated areal chart over the open patch. -/
theorem SeedDiamondRawInputs.seedMaster_backTransport_spatial
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {U : Set QuotientPoint} (hU : IsOpen U) (hPatch : U ⊆ (P.realize hχ hz).patch)
    (v : Source) (hm : ContDiffOn ℝ ∞ v.1 (seedMasterRayImage P U))
    (hψ : ContDiffOn ℝ ∞ v.2 (seedMasterRayImage P U))
    (hms : ∀ q ∈ seedMasterRayImage P U, (v.1 q).IsSymm) :
    let D := P.realize hχ hz
    (∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) (a : QuotientPoint), a ∈ U →
      ∀ i j : Index, i ≠ 0 → j ≠ 0 →
        seedMasterBackResidual D v O (facePastArealPole a.1 a.2) i j = 0) →
    ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) (p : Four), base p ∈ U →
      ∀ i j : Index, i ≠ 0 → j ≠ 0 → seedMasterBackResidual D v O p i j = 0 := by
  intro D hPole O p hp i j hi hj
  let a := base p
  let q := facePastArealPole a.1 a.2
  let Y := flatRicci_chart D.q O
  let n := O (stereo p)
  have hNorm : ‖n‖ = 1 := by simpa [n] using stereo_norm p
  obtain ⟨R, hRaxis, hR⟩ := seedMaster_backTransport_pole hNorm
  let Z := flatRicci_chart D.q R
  have hq : base q = base p := (pole_coords a.1 a.2).1
  have hZ : Z q = radialMap D.q a n := hR D.q a
  have hY : Y p = radialMap D.q a n := flatRicci_chart_point ..
  have hn : R (stereo q) = O (stereo p) := by
    rw [show stereo q = axis 0 from flatRicci_stereo_pole .., hRaxis]
  let J := jacobian Y p
  let K := jacobian Z q
  let A := K⁻¹ * J
  have hK := (SeedDiamondRawInputs.seedMaster_backTransport_det P hχ hz R (hPatch (hq.symm ▸ hp))).2.1
  have hKA : K * A = J := by
    rw [show A = K⁻¹ * J from rfl, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hK, Matrix.one_mul]
  have hClock (k : Index) (hk : k ≠ 0) : A 0 k = 0 :=
    P.seedMaster_backTransport_clockRow hχ hz O R (hPatch hp) hq hn k hk
  have hAtP := (P.seedMaster_backTransport_pullback hχ hz hU hPatch v hm hψ hms O hp).1
  have hAtQ := (P.seedMaster_backTransport_pullback hχ hz hU hPatch v hm hψ hms R (hq.symm ▸ hp)).1
  let T := Matrix.of (metricScalarRicciVariation c.gamma D.g v.1 D.field v.2 (Y p))
  have hP' : seedMasterBackResidual D v O p = Jᵀ * T * J := hAtP
  have hQ' : seedMasterBackResidual D v R q = Kᵀ * T * K := by
    have hPoint : Z q = Y p := hZ.trans hY.symm
    change seedMasterBackResidual D v R q =
      Kᵀ * Matrix.of (metricScalarRicciVariation c.gamma D.g v.1 D.field v.2 (Z q)) * K at hAtQ
    rw [hPoint] at hAtQ
    exact hAtQ
  have hCross : seedMasterBackResidual D v O p =
      Aᵀ * seedMasterBackResidual D v R q * A := by
    rw [hP', hQ', ← hKA, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hCross, pullTensor_entry]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = 0
  · subst k
    rw [hClock i hi, mul_zero, zero_mul]
  by_cases hl : l = 0
  · subst l
    rw [hClock j hj, zero_mul, zero_mul]
  rw [hPole R a hp k l hk hl, mul_zero]

end QG.Scalar.Laboratory
