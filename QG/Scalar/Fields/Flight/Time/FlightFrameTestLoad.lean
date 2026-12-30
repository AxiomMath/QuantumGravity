import QG.Scalar.Measurements.Survey.Rim.PilotRimShellInverse

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open private rimShellForget rimShellForget_test actionHessian_auxiliaryTests
  from QG.Scalar.Measurements.Survey.Rim.PilotRimShellInverse

local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

set_option synthInstance.maxHeartbeats 200000 in
theorem flight_frame_test_load {c : Constants} (B : StationaryEnergy c) :
    ∃ δ > (0:ℝ), ∃ K ≥ (1:ℝ), ∀ {y v : Amp}, inBall B.radius y →
    SmoothEnergy y → xNorm 2 y ≤ δ → SmoothEnergy v →
    ∀ d : TestAux, compactAux d →
      |fderiv ℝ (fderiv ℝ B.A) (coordinates 2 y,B.w (coordinates 2 y))
        (coordinates 2 v,0) (0,includeAux 2 d)| ≤ K * xNorm 2 v * dirichlet (testAux d) := by
  have hCenter : (0 : Phase) ∈ Metric.ball 0 B.radius := Metric.mem_ball_self B.positive
  have hDeriv : ContinuousAt (fderiv ℝ B.w) (0 : Phase) :=
    (B.graph_analytic 0 hCenter).fderiv.continuousAt
  have hNear : ∀ᶠ p : Phase in 𝓝 0, ‖fderiv ℝ B.w p‖ < 1 := by
    have hNorm : ContinuousAt (fun p : Phase => ‖fderiv ℝ B.w p‖) 0 :=
      ContinuousAt.norm (E := Phase →L[ℝ] Auxiliary 2) (f := fderiv ℝ B.w) hDeriv
    have hAtZero : ‖fderiv ℝ B.w (0 : Phase)‖ < 1 := by
      rw [B.graph_flat.fderiv, ContinuousLinearMap.opNorm_zero]
      exact zero_lt_one
    exact hNorm.eventually (gt_mem_nhds hAtZero)
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff.mp hNear
  let K := max 1 (B.bound * ‖rimShellForget‖)
  refine ⟨r/2, half_pos hr, K, le_max_left _ _, ?_⟩
  intro y v hy hs hSmall hv d hd
  let p := coordinates 2 y
  let q := coordinates 2 v
  let u := fderiv ℝ B.w p q
  let H := fderiv ℝ (fderiv ℝ B.A) (p, B.w p)
  let D := dirichlet (testAux d)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hBound : 0 ≤ B.bound := zero_le_one.trans B.bound_ge_one
  have hp : p ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm hy.1).trans_lt (hSmall.trans_lt (half_lt_self hr))
  have hu : ‖u‖ ≤ xNorm 2 v := by
    calc
      _ ≤ ‖fderiv ℝ B.w p‖ * ‖q‖ := (fderiv ℝ B.w p).le_opNorm q
      _ ≤ ‖q‖ := mul_le_of_le_one_left (norm_nonneg _) (hBall hp).le
      _ ≤ _ := coordinates_norm_le_xNorm (hv 2)
  have hForget : ‖rimShellForget u‖ ≤ ‖rimShellForget‖ * xNorm 2 v :=
    (rimShellForget.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg rimShellForget))
  have hInv := (B.constrained y hy hs).2.1
  have hAux (a : Auxiliary 2) : |H (0,a) (0,includeAux 2 d)| ≤ B.bound * ‖rimShellForget a‖ * D := by
    refine (dense_includeCompactAux 2).induction_on a (isClosed_le ?_ ?_) ?_
    · fun_prop
    · fun_prop
    · intro z
      rw [show H = fderiv ℝ (fderiv ℝ B.A) (coordinates 2 y, B.w (coordinates 2 y)) from rfl,
        actionHessian_auxiliaryTests B hy hs _ d z.property hd, rimShellForget_test,
        includeWeakAux_norm]
      exact (hInv.2 _ z.property).1 _ hd
  obtain ⟨_, hZero⟩ := B.rimShell_actionHessian (w := v) hy hs hv
  have hCancel : H (q,u) (0,includeAux 2 d) = 0 := hZero (includeAux 2 d)
  rw [show ((q,u) : FieldInput) = (q,0) + (0,u) by simp, map_add, add_apply] at hCancel
  change |H (q,0) (0,includeAux 2 d)| ≤ K * xNorm 2 v * D
  rw [eq_neg_of_add_eq_zero_left hCancel, abs_neg]
  calc
    _ ≤ B.bound * ‖rimShellForget u‖ * D := hAux u
    _ ≤ B.bound * (‖rimShellForget‖ * xNorm 2 v) * D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hForget hBound) hD
    _ = (B.bound * ‖rimShellForget‖) * xNorm 2 v * D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) hD

end QG.Scalar.Fields
