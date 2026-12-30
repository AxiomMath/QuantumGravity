import QG.Scalar.Measurements.Area.Traces.AngularNormalization

/-! Ambient extension of the normalized zonal moments away from the origin. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Area.Cone

open private solid_continuous_integrable from QG.Scalar.Measurements.Area.Focusing.AngularGreen

private def zonalMomentFactor (l m : ℕ) : ℝ :=
  (4*Real.pi/((m : ℝ)+1)) * degreeMultiplier l m

private def momentRadialFactor (l m : ℕ) (ρ : ℝ) : ℝ :=
  ρ⁻¹^l * (∑ k ∈ Finset.range (m+1),
    ρ^k * ((1-ρ)/2)^(m-k) * (m.choose k : ℝ) * zonalMomentFactor l k)

private def ambientZonalMoment (l : ℕ) (i : Fin (2*l+1)) (m : ℕ) (x : Space3) : ℝ :=
  ∫ n : Angle, modes.Y l i n.val * zonalCoordinate x n.val^m ∂solid

private theorem momentRadialFactor_at_one (l m : ℕ) :
    momentRadialFactor l m 1 = zonalMomentFactor l m := by
  unfold momentRadialFactor
  simp only [inv_one, one_pow, sub_self, zero_div, one_mul]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_self m))]
  · simp
  · intro k hk hkm
    have hd : m-k ≠ 0 := by
      have hk' := Finset.mem_range.mp hk
      omega
    simp [zero_pow hd]

private theorem ambientZonalMoment_eq_radial (l : ℕ) (i : Fin (2*l+1)) (m : ℕ)
    {x : Space3} (hx : x ≠ 0) :
    ambientZonalMoment l i m x = momentRadialFactor l m ‖x‖ * modes.Y l i x := by
  let ρ := ‖x‖
  have hρ : 0 < ρ := norm_pos_iff.mpr hx
  let e : Angle := ⟨ρ⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_cancel₀ hρ.ne'])⟩
  let Y := modes.Y l i
  let v := zonalCoordinate e.val
  let b := (1-ρ)/2
  let A (k : ℕ) := ρ^k * b^(m-k) * (m.choose k : ℝ)
  have hY : Continuous Y := (modes.smooth l i 0).continuous
  have hv : Continuous v := by unfold v zonalCoordinate; fun_prop
  have hPoint (n : Angle) : Y n.val * zonalCoordinate x n.val^m =
      ∑ k ∈ Finset.range (m+1), A k * (Y n.val * v n.val^k) := by
    have hX : x = ρ • e.val := by
      dsimp only [e]
      rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    have hz : zonalCoordinate x n.val = ρ*v n.val+b := by
      conv_lhs => rw [hX]
      unfold v b zonalCoordinate
      rw [real_inner_smul_left]
      ring
    rw [hz, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by unfold A; rw [mul_pow]; ring
  have hI (k : ℕ) :
      Integrable (fun n : Angle => A k * (Y n.val * v n.val^k)) solid :=
    solid_continuous_integrable ((hY.mul (hv.pow k)).const_mul (A k))
  have hJ (k : ℕ) :
      (∫ n : Angle, A k * (Y n.val * v n.val ^ k) ∂solid) =
        (A k * zonalMomentFactor l k) * Y e.val := by
    rw [integral_const_mul]
    change A k * (∫ n : Angle, modes.Y l i n.val * zonalCoordinate e.val n.val ^ k ∂solid) = _
    rw [zonalMoment_modes]
    dsimp only [Y, zonalMomentFactor]
    ring
  have hNorm : Y e.val = ρ⁻¹^l * Y x := modes.homogeneous l i ρ⁻¹ x
  unfold ambientZonalMoment
  rw [integral_congr_ae (ae_of_all _ hPoint), integral_finsetSum _ (fun k _ => hI k)]
  simp_rw [hJ, ← Finset.sum_mul]
  rw [hNorm]
  change (∑ k ∈ Finset.range (m+1), A k * zonalMomentFactor l k) * (ρ⁻¹^l * Y x) =
    (ρ⁻¹^l * ∑ k ∈ Finset.range (m+1), A k * zonalMomentFactor l k) * Y x
  ring

end QG.Scalar.Measurements.Area.Cone
