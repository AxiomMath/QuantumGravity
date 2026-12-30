import QG.Scalar.Fields.Operators.StrongUnitaryComparison
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Comparison with a moving graph ball by nearest points. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel
open private tendsto_unitary_symm_apply from QG.Scalar.Fields.Operators.StrongUnitaryComparison

set_option autoImplicit false

/-- The error relative to a rescaled closed convex set grows by at most
the speed of an available test curve at each point. The curves need only
stay feasible to the immediate right of the point of contact. -/
theorem newton_moving_ball {H : Hilbert} {K : Set H.E} (hne : K.Nonempty)
    (hClosed : IsClosed K) (hConvex : Convex ℝ K)
    (U : ℝ → Unitary H H) (hU : ∀ v, ContinuousOn (fun s => U s v) (Icc 0 1))
    (a : ℝ → ℝ) (hA : Continuous a) (ha : ∀ s, 0 < a s)
    {D : ℝ} (x : H.E)
    (ht : ∀ s ∈ Ico (0:ℝ) 1, ∀ v : H.E, (a s)⁻¹ • v ∈ K →
      ∃ (p : ℝ → H.E) (w : H.E), p s = v ∧
        HasDerivAt (fun b => U b (p b)) w s ∧ ‖w‖ ≤ D ∧
        ∀ᶠ b in 𝓝[>] s, (a b)⁻¹ • p b ∈ K)
    {v : H.E} (hv : (a 0)⁻¹ • v ∈ K) :
    ∃ w : H.E, (a 1)⁻¹ • w ∈ K ∧ ‖x - U 1 w‖ ≤ ‖x - U 0 v‖ + D := by
  let : InnerProductSpace ℝ H.E := InnerProductSpace.complexToReal
  let y (s : ℝ) := (a s)⁻¹ • (U s).symm x
  let d (s : ℝ) := a s * Metric.infDist (y s) K
  have hCont : ContinuousOn d (Icc 0 1) := by
    have hInv : ContinuousOn (fun s => (U s).symm x) (Icc 0 1) :=
      fun s hs => tendsto_unitary_symm_apply (fun z => hU z s hs) x
    have hY : ContinuousOn y (Icc 0 1) :=
      (hA.inv₀ (fun s => (ha s).ne')).continuousOn.smul hInv
    exact hA.continuousOn.mul ((Metric.continuous_infDist_pt K).comp_continuousOn hY)
  have hNorm (s : ℝ) (u : H.E) : a s * ‖y s - (a s)⁻¹ • u‖ = ‖x - U s u‖ := by
    rw [show y s = (a s)⁻¹ • (U s).symm x from rfl, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha s)), ← mul_assoc,
      mul_inv_cancel₀ (ha s).ne', one_mul, ← (U s).norm_map, map_sub,
      LinearIsometryEquiv.apply_symm_apply]
  have hLe (s : ℝ) (u : H.E) (hu : (a s)⁻¹ • u ∈ K) : d s ≤ ‖x - U s u‖ := by
    rw [← hNorm, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hu) (ha s).le
  have hMin (s : ℝ) : ∃ u, (a s)⁻¹ • u ∈ K ∧ d s = ‖x - U s u‖ := by
    obtain ⟨z,hz,hbest⟩ := exists_norm_eq_iInf_of_complete_convex hne hClosed.isComplete
      hConvex (y s)
    refine ⟨a s • z, by rwa [inv_smul_smul₀ (ha s).ne'], ?_⟩
    rw [← hNorm, inv_smul_smul₀ (ha s).ne', hbest]
    simp only [d, Metric.infDist_eq_iInf, dist_eq_norm]
  have hSlope (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) (r : ℝ) (hr : D < r) :
      ∃ᶠ b in 𝓝[>] s, slope d s b < r := by
    obtain ⟨u,hu,hEq⟩ := hMin s
    obtain ⟨p,w,hp,hDer,hSpeed,hStay⟩ := ht s hs u hu
    have hMove := (hDer.const_sub x).hasDerivWithinAt.liminf_right_slope_norm_le
      (show ‖-w‖ < r by rw [norm_neg]; exact hSpeed.trans_lt hr)
    refine (hMove.and_eventually (hStay.and self_mem_nhdsWithin)).mono ?_
    intro b hb
    obtain ⟨hb,hbK,hbs⟩ := hb
    rw [hp] at hb
    rw [slope_def_field, div_eq_inv_mul, hEq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub (hLe b _ hbK) le_rfl)
      (inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt hbs)))) hb
  have hBarrier (s : ℝ) : HasDerivAt (fun b => d 0 + D * b) D s := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul D).const_add (d 0)
  have hEnd := image_le_of_liminf_slope_right_le_deriv_boundary hCont
    (B := fun s => d 0 + D * s) (B' := fun _ => D) (by simp) (by fun_prop)
    (fun s _ => (hBarrier s).hasDerivWithinAt) hSlope (x := 1) (by norm_num)
  obtain ⟨w, hw, he⟩ := hMin 1
  rw [mul_one, he] at hEnd
  exact ⟨w, hw, hEnd.trans (add_le_add_left (hLe 0 v hv) D)⟩

end QG.Scalar.Laboratory
