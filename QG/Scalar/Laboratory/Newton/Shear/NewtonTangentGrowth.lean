import QG.Spectral.Displacement

/-! The cut energy graph admits an affine tangent step inside an expanding ball. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- The weighted real form bound keeps sufficiently short forward steps in the
growing graph ball, for either sign of the time multiplier. -/
theorem newton_tangent_growth {H : Hilbert} {E : Spectrum H} {p r A M : ℝ}
    (hA : 0 < A) (t s : ℝ) {v w y z : H.E}
    (hv : E.P (Iic r) v = v) (hw : E.P (Iic r) w = w)
    (hy : Graph (E.power p) v y) (hz : Graph (E.power p) w z)
    (hform : |(⟪y, z⟫_ℂ).re| ≤ M * ‖y‖ ^ 2)
    (hbound : ‖y‖ ≤ A * Real.exp ((|t| * M + 1) * s)) :
    ∀ᶠ b in 𝓝[>] s,
      let u := v + (b - s) • (t • w)
      E.P (Iic r) u = u ∧ E.graphBound p u (A * Real.exp ((|t| * M + 1) * b)) := by
  let : InnerProductSpace ℝ H.E := InnerProductSpace.complexToReal
  let rate := |t| * M + 1
  let R (b : ℝ) := A * Real.exp (rate * b)
  let Y (b : ℝ) := y + (b - s) • (t • z)
  let G (b : ℝ) := R b ^ 2 - ‖Y b‖ ^ 2
  have hRpos (b : ℝ) : 0 < R b := mul_pos hA (Real.exp_pos _)
  have hYs : Y s = y := by simp [Y]
  have hY : HasDerivAt Y (t • z) s := by
    simpa only [Y, id_eq, one_smul] using
      (((hasDerivAt_id s).sub_const s).smul_const (t • z)).const_add y
  have hYsq : HasDerivAt (fun b => ‖Y b‖ ^ 2) (2 * (t * (⟪y, z⟫_ℂ).re)) s := by
    have hInner : (⟪y, t • z⟫_ℂ).re = t * (⟪y, z⟫_ℂ).re := by
      rw [← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul]
    have hd := hY.norm_sq
    rw [hYs, real_inner_eq_re_inner ℂ] at hd
    change HasDerivAt (fun b => ‖Y b‖ ^ 2) (2 * (⟪y, t • z⟫_ℂ).re) s at hd
    rwa [hInner] at hd
  have hR : HasDerivAt R (A * (Real.exp (rate * s) * rate)) s := by
    simpa only [id, mul_one] using (((hasDerivAt_id s).const_mul rate).exp.const_mul A)
  have hG : HasDerivAt G (2 * rate * R s ^ 2 - 2 * (t * (⟪y, z⟫_ℂ).re)) s := by
    convert (hR.pow 2).sub hYsq using 1
    simp only [R]
    ring
  change ‖y‖ ≤ R s at hbound
  have hGpos : ∀ᶠ b in 𝓝[>] s, 0 < G b := by
    rcases hbound.lt_or_eq with hlt | heq
    · have hGs : 0 < G s := by
        change 0 < R s ^ 2 - ‖Y s‖ ^ 2
        rw [hYs]
        exact sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (hRpos s).le).mpr hlt)
      exact nhdsWithin_le_nhds (hG.continuousAt.eventually (eventually_gt_nhds hGs))
    · have hGs : G s = 0 := by simp [G, hYs, heq]
      have hypos : 0 < ‖y‖ := heq.symm ▸ hRpos s
      have hFormSigned : t * (⟪y, z⟫_ℂ).re ≤ |t| * (M * ‖y‖ ^ 2) := by
        calc
          _ ≤ |t * (⟪y, z⟫_ℂ).re| := le_abs_self _
          _ = |t| * |(⟪y, z⟫_ℂ).re| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hform (abs_nonneg t)
      have hDerivative : 0 < 2 * rate * R s ^ 2 - 2 * (t * (⟪y, z⟫_ℂ).re) := by
        rw [← heq]
        have hySq : 0 < ‖y‖ ^ 2 := pow_pos hypos _
        dsimp only [rate]
        nlinarith only [hFormSigned, hySq]
      have hSlope := hG.tendsto_slope.mono_left (nhdsGT_le_nhdsNE s)
      filter_upwards [hSlope.eventually (eventually_gt_nhds hDerivative), self_mem_nhdsWithin]
        with b hb (hsb : s < b)
      exact pos_of_slope_pos hsb hb hGs
  filter_upwards [hGpos] with b hb
  let P := E.P (Iic r)
  have hProjSmul (a : ℝ) (x : H.E) : P (a • x) = a • P x :=
    (P.restrictScalars ℝ).map_smul a x
  refine ⟨?_, Y b, ?_, ?_⟩
  · change P (v + (b - s) • (t • w)) = _
    rw [map_add, hProjSmul, hProjSmul, hv, hw]
  · apply graphMem.mpr
    have hStep := (E.power p).graph.smul_mem ((b - s : ℝ) : ℂ)
      ((E.power p).graph.smul_mem (t : ℂ) (graphMem.mp hz))
    simpa only [Y, Prod.smul_mk, Prod.mk_add_mk, Complex.coe_smul] using
      (E.power p).graph.add_mem (graphMem.mp hy) hStep
  · exact (sq_le_sq₀ (norm_nonneg _) (hRpos b).le).mp (sub_pos.mp hb).le

end QG.Scalar.Laboratory
