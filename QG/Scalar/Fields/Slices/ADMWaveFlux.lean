import QG.Scalar.Fields.Reconstruction.CausalCone
import QG.Scalar.Geometry.Dirichlet.PerturbSobolev

/-! Directional control of the ADM wave energy by enclosing ellipsoids. -/

noncomputable section

open Matrix
open scoped InnerProductSpace Matrix

namespace QG.Scalar.Fields

open ScalarModel

/-- Spatial component of the signed energy flux. -/
def admWaveFlux (h : Mat3) (N : ℝ) (V : Axis → ℝ) (U : ADMFirstOrderState) (k : Axis) : ℝ :=
  admWaveEnergyPair h U (admWaveSymbol h N V (fun j => axis k j) U)

theorem admWaveEnergy_nonneg {h : Mat3} (hh : h.PosDef) (U : ADMFirstOrderState) :
    0 ≤ admWaveEnergyPair h U U := by
  have hq := hh.inv.posSemidef.dotProduct_mulVec_nonneg U.2.1
  simp only [star_trivial] at hq
  unfold admWaveEnergyPair admSpatialPair
  nlinarith only [hq, sq_nonneg U.1, sq_nonneg U.2.2]

private theorem admWaveFlux_formula {h : Mat3} (hh : h.PosDef) (N : ℝ)
    (V n : Axis → ℝ) (U : ADMFirstOrderState) :
    admWaveEnergyPair h U (admWaveSymbol h N V n U) =
      -(n ⬝ᵥ V) * admWaveEnergyPair h U U - (2 * N * U.1) * admSpatialPair h⁻¹ n U.2.1 := by
  have hs := isHermitian_iff_isSymm.mp hh.inv.1
  simp only [admWaveEnergyPair, admWaveSymbol, admSpatialPair, mulVec_sub, mulVec_smul,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hs.dotProduct_mulVec_comm (x := U.2.1) (y := n)]
  ring

/-- The spatial flux components contract to the ADM flux at every conormal. -/
theorem admWaveFlux_dot {h : Mat3} (hh : h.PosDef) (N : ℝ) (V n : Axis → ℝ)
    (U : ADMFirstOrderState) :
    (∑ k, n k * admWaveFlux h N V U k) =
      admWaveEnergyPair h U (admWaveSymbol h N V n U) := by
  have he (i : Axis) (u : Axis → ℝ) : (fun j => axis i j) ⬝ᵥ u = u i := by
    simp [dotProduct, axis]
  unfold admWaveFlux
  simp_rw [admWaveFlux_formula hh, admSpatialPair, he]
  let Q := admWaveEnergyPair h U U
  let W := h⁻¹ *ᵥ U.2.1
  let B := 2 * N * U.1
  change (∑ k, n k * (-V k * Q - B * W k)) =
    -(∑ k, n k * V k) * Q - B * (∑ k, n k * W k)
  calc
    _ = -(∑ k, (n k * V k) * Q) - ∑ k, B * (n k * W k) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum, neg_mul]

private theorem inner_axis_sum (T : Space3 →L[ℝ] Space3) (z u : Space3) :
    ∑ k, ⟪z, T (axis k)⟫_ℝ * u k = ⟪z, T u⟫_ℝ := by
  have h := congrArg (fun v : Space3 => ⟪z, T v⟫_ℝ) (QG.Geometry.axis_sum u)
  simpa only [map_sum, map_smul, inner_sum, real_inner_smul_right, mul_comm] using h

/-- An ellipsoid containing the ADM velocity set gives the signed inequality
required by the backward wave cutoff, with exactly the ellipsoid's centre
and linear metric. -/
theorem admWaveFlux_ellipsoid {h : Mat3} (hh : h.PosDef) {N : ℝ} (hN : 0 ≤ N)
    (V : Axis → ℝ) (U : ADMFirstOrderState) (T : Space3 →L[ℝ] Space3) (w z : Space3)
    (henclose : ∀ v : Space3, (fun k => v k) ∈ admVelocities h N V → ‖T (v-w)‖ ≤ 1) :
    ⟪z, T w⟫_ℝ * admWaveEnergyPair h U U -
        (∑ k, ⟪z, T (axis k)⟫_ℝ * admWaveFlux h N V U k) ≤
      ‖z‖ * admWaveEnergyPair h U U := by
  let n : Axis → ℝ := fun k => ⟪z, T (axis k)⟫_ℝ
  let Q := admWaveEnergyPair h U U
  obtain ⟨_,_,l,hl,_,hlo⟩ := adm_velocity_support_attained (N := N) (V := V) hh n
  let v : Space3 := WithLp.toLp 2 l
  have hv : ‖T (v-w)‖ ≤ 1 := henclose v hl
  have he : n ⬝ᵥ l = ⟪z, T v⟫_ℝ := inner_axis_sum T z v
  have hF := (abs_le.mp (adm_wave_flux_bound hh hN V n U)).1
  have hF' : (n ⬝ᵥ l) * Q ≤
      admWaveEnergyPair h U (admWaveSymbol h N V n U) := by
    rw [hlo]
    dsimp [Q]
    linarith only [hF]
  have hb : -‖z‖ ≤ ⟪z, T (v-w)⟫_ℝ := by
    have hC := (abs_le.mp (abs_real_inner_le_norm z (T (v-w)))).1
    have hprod := mul_le_mul_of_nonneg_left hv (norm_nonneg z)
    linarith only [hC,hprod]
  rw [map_sub,inner_sub_right,← he] at hb
  have hmul := mul_le_mul_of_nonneg_right hb (admWaveEnergy_nonneg hh U)
  change ⟪z, T w⟫_ℝ * Q - (∑ k, n k * admWaveFlux h N V U k) ≤ ‖z‖ * Q
  rw [admWaveFlux_dot hh]
  nlinarith only [hmul,hF']

end QG.Scalar.Fields
