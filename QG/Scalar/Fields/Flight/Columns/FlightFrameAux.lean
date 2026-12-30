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

open scoped InnerProductSpace
open private rimShellForget rimShellForget_test actionHessian_auxiliaryTests
  from QG.Scalar.Measurements.Survey.Rim.PilotRimShellInverse
open private includeCompactWeak dense_includeCompactWeak
  from QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse
open private graph_action_analyticAt from QG.Scalar.Geometry.Dirichlet.ReducedSlope

attribute [local instance] rimShellWeakAuxNormedSpace

theorem flight_frame_aux {c : Constants} (B : StationaryEnergy c)
    {y v w : Amp} (hy : inBall B.radius y) (hs : SmoothEnergy y)
    (hv : SmoothEnergy v) (hw : SmoothEnergy w) (a b : Auxiliary 2)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    let p := coordinates 2 y
    let q := coordinates 2 v
    let r := coordinates 2 w
    let H := fderiv ℝ (fderiv ℝ B.A) (p,B.w p)
    (∀ d : TestAux, compactAux d → |H (q,a) (0,includeAux 2 d)| ≤ L * dirichlet (testAux d)) →
    (∀ d : TestAux, compactAux d → |H (r,b) (0,includeAux 2 d)| ≤ M * dirichlet (testAux d)) →
    |fderiv ℝ (fderiv ℝ B.e) p q r - H (q,a) (r,b)| ≤ B.bound * L * M := by
  intro p q r H hTrialA hTrialB
  let u := fderiv ℝ B.w p q
  let z := fderiv ℝ B.w p r
  let δ := a-u
  let η := b-z
  let W := rimShellForget
  obtain ⟨hReduced, hOrthQ⟩ := B.rimShell_actionHessian (w := w) hy hs hv
  obtain ⟨_, hOrthR⟩ := B.rimShell_actionHessian (w := v) hy hs hw
  change fderiv ℝ (fderiv ℝ B.e) p q r = H (q,u) (r,0) at hReduced
  change ∀ s : Auxiliary 2, H (q,u) (0,s) = 0 at hOrthQ
  change ∀ s : Auxiliary 2, H (r,z) (0,s) = 0 at hOrthR
  have hSmooth : ContDiffAt ℝ 2 B.A (p,B.w p) := (graph_action_analyticAt B hy).contDiffAt
  have hSym (s s' : FieldInput) : H s s' = H s' s :=
    (hSmooth.isSymmSndFDerivAt (by norm_num)).eq s s'
  have hExact : fderiv ℝ (fderiv ℝ B.e) p q r = H (q,u) (r,z) := by
    rw [show ((r,z) : FieldInput) = (r,0)+(0,z) by simp, map_add, hOrthQ z, add_zero]
    exact hReduced
  have hSplitA : ((q,a) : FieldInput) = (q,u)+(0,δ) := by simp [δ]
  have hSplitB : ((r,b) : FieldInput) = (r,z)+(0,η) := by simp [η]
  have hCross : H (0,δ) (r,z) = 0 := (hSym (0,δ) (r,z)).trans (hOrthR δ)
  have hTrial : H (q,a) (r,b) = H (q,u) (r,z) + H (0,δ) (0,η) := by
    conv_lhs => rw [hSplitA, hSplitB]
    simp only [map_add, add_apply, hOrthQ η, hCross, add_zero, zero_add]
  obtain ⟨hsₐ,hi,_,_⟩ := B.constrained y hy hs
  obtain ⟨T,hT,hInv⟩ := weakAuxiliaryInverse_of_InverseBound hsₐ hs hi
  have hAgree (s s' : Auxiliary 2) : H (0,s) (0,s') = ⟪T (W s),W s'⟫_ℝ := by
    refine (dense_includeCompactAux 2).induction_on₂ (p := fun s s' =>
      H (0,s) (0,s') = ⟪T (W s),W s'⟫_ℝ) (isClosed_eq ?_ ?_) ?_ s s'
    · fun_prop
    · fun_prop
    · intro d d'
      rw [show W = rimShellForget from rfl, rimShellForget_test, rimShellForget_test,
        hT d.val d'.val d.property d'.property]
      exact actionHessian_auxiliaryTests B hy hs _ _ d.property d'.property
  have hLoadNorm (s : Auxiliary 2) {C : ℝ} (hC : 0 ≤ C)
      (hTest : ∀ d : TestAux, compactAux d →
        |H (0,s) (0,includeAux 2 d)| ≤ C * dirichlet (testAux d)) : ‖T (W s)‖ ≤ C := by
    have hLoad (d : WeakAuxiliary) : |⟪T (W s),d⟫_ℝ| ≤ C * ‖d‖ := by
      refine dense_includeCompactWeak.induction_on d (isClosed_le ?_ ?_) ?_
      · fun_prop
      · fun_prop
      · intro e
        change |⟪T (W s),includeWeakAux e.val⟫_ℝ| ≤ C * ‖includeWeakAux e.val‖
        rw [← rimShellForget_test e.val, ← hAgree s (includeAux 2 e.val),
          rimShellForget_test, includeWeakAux_norm]
        exact hTest e.val e.property
    by_cases hZero : ‖T (W s)‖ = 0
    · rwa [hZero]
    have h := hLoad (T (W s))
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), pow_two] at h
    exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZero))
  have hLeft : ‖T (W δ)‖ ≤ L := by
    refine hLoadNorm δ hL fun d hd => ?_
    have h := hTrialA d hd
    rwa [hSplitA, map_add, add_apply, hOrthQ, zero_add] at h
  have hRight : ‖T (W η)‖ ≤ M := by
    refine hLoadNorm η hM fun d hd => ?_
    have h := hTrialB d hd
    rwa [hSplitB, map_add, add_apply, hOrthR, zero_add] at h
  have hWeak : ‖W η‖ ≤ B.bound * M := by
    have h := hInv (T (W η))
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_left hRight hi.1.le)
  rw [hExact, hTrial, sub_add_cancel_left, abs_neg, hAgree]
  calc
    _ ≤ ‖T (W δ)‖ * ‖W η‖ := abs_real_inner_le_norm _ _
    _ ≤ L * (B.bound * M) := mul_le_mul hLeft hWeak (norm_nonneg _) hL
    _ = _ := by ring

end QG.Scalar.Fields
