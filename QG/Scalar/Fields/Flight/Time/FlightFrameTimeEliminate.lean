import QG.Scalar.Fields.Flight.Columns.FlightFrameAux
import QG.Scalar.Fields.Flight.Time.FlightFrameTestLoad

/-! Recover the tested stationary graph from a compact auxiliary residual. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open private rimShellForget rimShellForget_test actionHessian_auxiliaryTests
  from QG.Scalar.Measurements.Survey.Rim.PilotRimShellInverse
open private dense_includeCompactWeak from QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse
open private graph_action_analyticAt from QG.Scalar.Geometry.Dirichlet.ReducedSlope

attribute [local instance] rimShellWeakAuxNormedSpace

theorem flight_frame_time_eliminate {c : Constants} (B : StationaryEnergy c) :
    ∃ δ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ {y : Amp}, inBall B.radius y →
      SmoothEnergy y → xNorm 2 y ≤ δ →
      ∀ (a : Auxiliary 2) (P : FieldInput →L[ℝ] ℝ) {L : ℝ}, 0 ≤ L →
      let p := coordinates 2 y
      let H := fderiv ℝ (fderiv ℝ B.A) (p,B.w p)
      (∀ d : TestAux, compactAux d →
        |H (0,a) (0,includeAux 2 d) + P (0,includeAux 2 d)| ≤ L * dirichlet (testAux d)) →
      ∀ {v : Amp}, SmoothEnergy v →
        |H (0,a) (coordinates 2 v,0) - P (0,fderiv ℝ B.w p (coordinates 2 v))| ≤
          C * L * xNorm 2 v := by
  obtain ⟨δ, hδ, K, hK, hLoad⟩ := flight_frame_test_load B
  refine ⟨δ, hδ, B.bound * K, one_le_mul_of_one_le_of_one_le B.bound_ge_one hK, ?_⟩
  intro y hy hs hSmall a P L hL p H hTrial v hv
  let q := coordinates 2 v
  let u := fderiv ℝ B.w p q
  let W := rimShellForget
  obtain ⟨_, hOrth⟩ := B.rimShell_actionHessian (w := v) hy hs hv
  change ∀ b : Auxiliary 2, H (q,u) (0,b) = 0 at hOrth
  have hCancel (b : Auxiliary 2) : H (q,0) (0,b) + H (0,u) (0,b) = 0 := by
    have h := hOrth b
    rwa [show ((q,u) : FieldInput) = (q,0) + (0,u) by simp, map_add, add_apply] at h
  have hSmooth : ContDiffAt ℝ 2 B.A (p,B.w p) := (graph_action_analyticAt B hy).contDiffAt
  have hSym (s s' : FieldInput) : H s s' = H s' s :=
    (hSmooth.isSymmSndFDerivAt (by norm_num)).eq s s'

  obtain ⟨hStat, hInvBound, _, _⟩ := B.constrained y hy hs
  obtain ⟨T, hT, hInv⟩ := weakAuxiliaryInverse_of_InverseBound hStat hs hInvBound
  have hAgree (b b' : Auxiliary 2) : H (0,b) (0,b') = ⟪T (W b),W b'⟫_ℝ := by
    refine (dense_includeCompactAux 2).induction_on₂ (p := fun b b' =>
      H (0,b) (0,b') = ⟪T (W b),W b'⟫_ℝ) (isClosed_eq ?_ ?_) ?_ b b'
    · fun_prop
    · fun_prop
    · intro d d'
      rw [show W = rimShellForget from rfl, rimShellForget_test, rimShellForget_test,
        hT d.val d'.val d.property d'.property]
      exact actionHessian_auxiliaryTests B hy hs _ _ d.property d'.property
  have hWeakLoad (b : WeakAuxiliary) : |⟪T (W u),b⟫_ℝ| ≤ (K * xNorm 2 v) * ‖b‖ := by
    refine dense_includeCompactWeak.induction_on b (isClosed_le ?_ ?_) ?_
    · fun_prop
    · fun_prop
    · intro d
      change |⟪T (W u),includeWeakAux d.val⟫_ℝ| ≤ _ * ‖includeWeakAux d.val‖
      rw [← rimShellForget_test, ← hAgree u (includeAux 2 d.val),
        eq_neg_of_add_eq_zero_right (hCancel (includeAux 2 d.val)), abs_neg,
        rimShellForget_test, includeWeakAux_norm]
      exact hLoad hy hs hSmall hv d.val d.property
  have hTestNorm : ‖T (W u)‖ ≤ K * xNorm 2 v := by
    by_cases hZero : ‖T (W u)‖ = 0
    · rw [hZero]
      exact mul_nonneg (zero_le_one.trans hK) (Real.sqrt_nonneg _)
    have h := hWeakLoad (T (W u))
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), pow_two] at h
    exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZero))
  have hWeak : ‖W u‖ ≤ B.bound * (K * xNorm 2 v) := by
    have h := hInv (T (W u))
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_left hTestNorm (zero_le_one.trans B.bound_ge_one))

  have hResidual (b : Auxiliary 2) : |H (0,a) (0,b) + P (0,b)| ≤ L * ‖W b‖ := by
    refine (dense_includeCompactAux 2).induction_on b (isClosed_le ?_ ?_) ?_
    · fun_prop
    · fun_prop
    · intro d
      rw [show W = rimShellForget from rfl, rimShellForget_test, includeWeakAux_norm]
      exact hTrial d.val d.property
  have hMixed : H (0,a) (q,0) = -H (0,a) (0,u) := by
    rw [hSym (0,a) (q,0), eq_neg_of_add_eq_zero_left (hCancel a), hSym (0,u) (0,a)]
  change |H (0,a) (q,0) - P (0,u)| ≤ _
  rw [hMixed, show -H (0,a) (0,u) - P (0,u) = -(H (0,a) (0,u) + P (0,u)) by ring, abs_neg]
  calc
    _ ≤ L * ‖W u‖ := hResidual u
    _ ≤ L * (B.bound * (K * xNorm 2 v)) := mul_le_mul_of_nonneg_left hWeak hL
    _ = _ := by ring

end QG.Scalar.Fields
