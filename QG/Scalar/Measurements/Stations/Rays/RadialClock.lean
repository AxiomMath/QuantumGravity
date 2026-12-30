import QG.Scalar.Measurements.NullFaces.Charts.SeedArealRadialEinstein
import QG.Scalar.Measurements.Stations.MarkedRadius

/-! Recover the actual affine density from the scalar on the ray. This
removes the need to choose a separate family of transverse charts. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel
open QG.ScalarModel.Null (Seed Completion Param)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Canonical.Null

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {z : Label} {χ : Test} {θ : Param}
  (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)

private theorem density_continuous :
    ContinuousOn (fun r : ℝ => E.fields.k (0,r)) (Icc 0 E.rim) :=
  E.fields.smooth.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hr => ⟨E.zero_u,E.arc hr⟩)

private theorem density_initial : E.fields.k (0,0) = 1 :=
  (E.fields.vertex 0 E.zero_u).2.2.2.1

/-- The rr equation gives a lower secant of one, including the vertex. -/
theorem radial_clock_lower :
    let D := E.realize hχ hz
    ∀ r ∈ Icc 0 D.rim, 1 ≤ D.k (0,r) ∧ r ≤ D.affine r := by
  intro D
  have hmk : MonotoneOn (fun r => D.k (0,r)) (Icc 0 D.rim) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (density_continuous E) ?_ ?_
    · intro r hr
      rw [interior_Icc] at hr
      exact (E.realize_radialConstraint hχ hz (Ioo_subset_Ioc_self hr)).differentiableAt.differentiableWithinAt
    intro r hr
    rw [interior_Icc] at hr
    have hD := E.realize_radialConstraint hχ hz (Ioo_subset_Ioc_self hr)
    refine le_trans ?_ hD.deriv.ge
    have hk : 0 < D.k (0,r) := E.fields.k_pos _ ⟨E.zero_u,E.arc (Ioo_subset_Icc_self hr)⟩
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (QG.Geometry.gamma_pos c).le
      (by norm_num)) hr.1.le) hk.le) (sq_nonneg _)
  have h0 : (0 : ℝ) ∈ Icc 0 D.rim := ⟨le_rfl,E.rim_pos.le⟩
  have hk (r : ℝ) (hr : r ∈ Icc 0 D.rim) : 1 ≤ D.k (0,r) :=
    (density_initial E).ge.trans (hmk h0 hr hr.1)
  intro r hr
  have h := affine_secant_lower D (k₀ := 1) (fun s hs => hk s (Ioc_subset_Icc_self hs))
    h0 hr hr.1
  rw [D.ends.1,sub_zero,sub_zero,one_mul] at h
  exact ⟨hk r hr,h⟩

/-- On the full closed interval recover k by integrating the logarithmic
radial equation. The integrand uses the supplied continuous extension of
the literal radial derivative, with equality only needed at positive radii. -/
theorem radial_clock_integral (F : ℝ → ℝ) (hF : ContinuousOn F (Icc 0 E.rim))
    (hRead : ∀ s ∈ Ioc 0 E.rim, φr (E.realize hχ hz) s = F s) :
    ∀ r ∈ Icc 0 E.rim, E.fields.k (0,r) =
      Real.exp (∫ s in (0 : ℝ)..r, c.gamma / 4 * s * (F s)^2) := by
  let k (s : ℝ) := E.fields.k (0,s)
  have hk (s : ℝ) (hs : s ∈ Icc 0 E.rim) : 0 < k s :=
    E.fields.k_pos _ ⟨E.zero_u,E.arc hs⟩
  have hLog : ContinuousOn (fun s => Real.log (k s)) (Icc 0 E.rim) :=
    (density_continuous E).log (fun s hs => (hk s hs).ne')
  have hInt : ContinuousOn (fun s => c.gamma / 4 * s * (F s)^2) (Icc 0 E.rim) :=
    (continuousOn_const.mul continuousOn_id).mul (hF.pow 2)
  intro r hr
  have hSub : Icc 0 r ⊆ Icc 0 E.rim := Icc_subset_Icc_right hr.2
  have hDeriv (s : ℝ) (hs : s ∈ Ioo 0 r) :
      HasDerivAt (fun u => Real.log (k u)) (c.gamma / 4 * s * (F s)^2) s := by
    have hs' : s ∈ Ioc 0 E.rim := ⟨hs.1,hs.2.le.trans hr.2⟩
    have hp := (hk s (Ioc_subset_Icc_self hs')).ne'
    have hd : HasDerivAt k (c.gamma / 4 * s * k s * (φr (E.realize hχ hz) s)^2) s :=
      E.realize_radialConstraint hχ hz hs'
    rw [hRead _ hs'] at hd
    convert hd.log hp using 1
    field_simp
  have hIntegrable := (hInt.mono hSub).intervalIntegrable_of_Icc (μ := volume) hr.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (hLog.mono hSub) hDeriv
    hIntegrable,show k 0 = 1 from density_initial E,Real.log_one,sub_zero,Real.exp_log (hk r hr)]

end QG.Scalar.Measurements.Stations
