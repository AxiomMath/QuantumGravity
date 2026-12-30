import QG.Scalar.Measurements.Survey.Rim.PilotRimShellAction
import QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse
import QG.Scalar.Geometry.MassVariation.MassRayDirichletEvaluation

/-! Estimate the exact auxiliary correction using the weak inverse. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry
open Filter
open scoped InnerProductSpace Topology

open private graph_action_analyticAt realizeAux_line auxFields_line_smooth
  from QG.Scalar.Geometry.Dirichlet.ReducedSlope
open private includeCompactWeak dense_includeCompactWeak from QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2500000

local instance rimShellWeakAuxNormedSpace : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

private def rimShellForget : Auxiliary 2 →L[ℝ] WeakAuxiliary :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : AuxiliarySlot => ScalarCompletion 0)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun q => dirichletForget (Nat.zero_le 2) ∘L slot q)

private theorem rimShellForget_test (u : TestAux) :
    rimShellForget (includeAux 2 u) = includeWeakAux u := by
  apply PiLp.ext
  intro i
  change dirichletForget (Nat.zero_le 2) (slot i (includeAux 2 u)) = includeScalar 0 (testSlot i u)
  rw [slot_test, dirichletForget_test]

private theorem actionHessian_auxiliaryTests {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) (hs : SmoothEnergy y)
    (u v : TestAux) (hu : compactAux u) (hv : compactAux v) :
    let z := (coordinates 2 y, B.w (coordinates 2 y))
    fderiv ℝ (fderiv ℝ B.A) z (0,includeAux 2 u) (0,includeAux 2 v) =
      auxiliaryHessian (Energy.action c y 0) (B.lift y) (testAux u) (testAux v) := by
  intro z
  let p := B.w (coordinates 2 y)
  let U := includeAux 2 u
  let V := includeAux 2 v
  let A := B.lift y
  let γ (t : ℝ) : FieldInput := (coordinates 2 y,p+t • U)
  let G (t s : ℝ) := Energy.action c y 0 (A + t • testAux u + s • testAux v)
  have hγ (t : ℝ) : γ t = z + t • (0,U) := by simp [γ,z,p]
  have hγ₀ : γ 0 = z := by simp [hγ]
  have hLine : HasDerivAt γ (0,U) 0 := by
    rw [show γ = fun t => z + t • ((0,U) : FieldInput) from funext hγ]
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const
      ((0,U) : FieldInput)).const_add z
  have hF : AnalyticAt ℝ B.A z := graph_action_analyticAt B hy
  have hD : HasDerivAt (fun t => fderiv ℝ B.A (γ t) (0,V))
      (fderiv ℝ (fderiv ℝ B.A) z (0,U) (0,V)) 0 := by
    let eval : (FieldInput →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0,V)
    have hh := hF.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine hγ₀.symm
    exact eval.hasFDerivAt.comp_hasDerivAt 0 hh
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, AnalyticAt ℝ B.A (γ t) :=
    hLine.continuousAt.tendsto.eventually (hγ₀.symm ▸ hF.eventually_analyticAt)
  have hSmall : ∀ᶠ t : ℝ in 𝓝 0, xNorm 2 y + ‖p + t • U‖ < 2 * B.radius := by
    have hc : Continuous (fun t : ℝ => xNorm 2 y + ‖p+t • U‖) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using B.graph_in_action y hy))
  have ha : ∀ f ∈ auxFields A, ∀ n : ℕ, ContDiff ℝ n f :=
    fun f hf => ((B.constrained y hy hs).1.regular f hf).1
  have heq : (fun t => fderiv ℝ B.A (γ t) (0,V)) =ᶠ[𝓝 0] fun t => deriv (G t) 0 := by
    filter_upwards [hNear,hSmall] with t ht hsmall
    have hsmall' : ∀ᶠ s : ℝ in 𝓝 0, xNorm 2 y + ‖p+t • U+s • V‖ < 2*B.radius := by
      have hc : Continuous (fun s : ℝ => xNorm 2 y + ‖p+t • U+s • V‖) := by fun_prop
      exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hsmall))
    have hline (s : ℝ) : γ t + s • ((0,V) : FieldInput) = (coordinates 2 y,p+t • U+s • V) := by
      simp [γ]
    have hrecovery : (fun s => B.A (γ t + s • ((0,V) : FieldInput))) =ᶠ[𝓝 0] G t := by
      filter_upwards [hsmall'] with s hsize
      have hreal :
          realizeAux (p+t • U+s • V) = A+t • testAux u+s • testAux v := by
        rw [realizeAux_line, realizeAux_line, realizeAux_test, realizeAux_test]
        rfl
      have hsmooth : ∀ f ∈ auxFields (realizeAux (p + t • U + s • V)), ∀ n : ℕ, ContDiff ℝ n f := by
        rw [hreal]
        exact auxFields_line_smooth (auxFields_line_smooth ha hu t) hv s
      rw [hline, B.action_recovery _ _ hs hsize hsmooth, hreal]
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const ((0,V) : FieldInput)).const_add (γ t)
    have hh : HasDerivAt (fun s : ℝ => γ t + s • ((0,V) : FieldInput)) (0,V) 0 := by
      simpa only [one_smul] using h
    have hA := ht.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hh (by simp)
    exact (hA.congr_of_eventuallyEq hrecovery.symm).deriv.symm
  exact (hD.congr_of_eventuallyEq heq.symm).deriv.symm

/-- A bound on the mixed action Hessian tested only against compact
auxiliary fields bounds the exact diagonal stationary correction.
The multiplier is the original weak Dirichlet inverse bound. -/
theorem StationaryEnergy.rimShell_auxiliaryCorrection {c : Constants} (B : StationaryEnergy c)
    {y v : Amp} (hy : inBall B.radius y) (hs : SmoothEnergy y) (hv : SmoothEnergy v)
    {L : ℝ} (hL : 0 ≤ L)
    (hMix : ∀ a : TestAux, compactAux a →
      |fderiv ℝ (fderiv ℝ B.A) (coordinates 2 y,B.w (coordinates 2 y))
        (coordinates 2 v,0) (0,includeAux 2 a)| ≤ L * dirichlet (testAux a)) :
    let p := coordinates 2 y
    let q := coordinates 2 v
    |fderiv ℝ (fderiv ℝ B.e) p q q -
      fderiv ℝ (fderiv ℝ B.A) (p,B.w p) (q,0) (q,0)| ≤ B.bound * L^2 := by
  intro p q
  let H := fderiv ℝ (fderiv ℝ B.A) (p,B.w p)
  let u := fderiv ℝ B.w p q
  let W := rimShellForget
  obtain ⟨hsₐ,hi,_,_⟩ := B.constrained y hy hs
  obtain ⟨T,hT,hInv⟩ := weakAuxiliaryInverse_of_InverseBound hsₐ hs hi
  have hagree (a b : Auxiliary 2) : H (0,a) (0,b) = ⟪T (W a),W b⟫_ℝ := by
    refine (dense_includeCompactAux 2).induction_on₂ (p := fun a b =>
      H (0,a) (0,b) = ⟪T (W a),W b⟫_ℝ) (isClosed_eq ?_ ?_) ?_ a b
    · fun_prop
    · fun_prop
    · intro a b
      rw [show W = rimShellForget from rfl, rimShellForget_test, rimShellForget_test,
        hT a.val b.val a.property b.property]
      exact actionHessian_auxiliaryTests B hy hs _ _ a.property b.property
  obtain ⟨_,hZero⟩ := B.rimShell_actionHessian (w := v) hy hs hv
  change ∀ a : Auxiliary 2, H (q,u) (0,a) = 0 at hZero
  have hMixed (a : TestAux) (ha : compactAux a) :
      |⟪T (W u),includeWeakAux a⟫_ℝ| ≤ L*‖includeWeakAux a‖ := by
    rw [← rimShellForget_test, ← hagree u (includeAux 2 a)]
    have hz := hZero (includeAux 2 a)
    rw [show ((q,u) : FieldInput) = (q,0)+(0,u) by simp, map_add, add_apply] at hz
    rw [eq_neg_of_add_eq_zero_right hz, abs_neg, rimShellForget_test, includeWeakAux_norm]
    exact hMix a ha
  have hLoad (b : WeakAuxiliary) : |⟪T (W u),b⟫_ℝ| ≤ L*‖b‖ := by
    refine dense_includeCompactWeak.induction_on b (isClosed_le ?_ ?_) ?_
    · fun_prop
    · fun_prop
    · intro a
      exact hMixed a.val a.property
  have hnorm : ‖T (W u)‖ ≤ L := by
    by_cases h : ‖T (W u)‖ = 0
    · rwa [h]
    have hh := hLoad (T (W u))
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), pow_two] at hh
    exact le_of_mul_le_mul_right hh (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
  have hinv : ‖W u‖ ≤ B.bound * L := by
    have h := hInv (T (W u))
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_left hnorm hi.1.le)
  have hdiag := B.rimShell_actionDiagonal hy hs hv
  change fderiv ℝ (fderiv ℝ B.e) p q q = H (q,0) (q,0) - H (0,u) (0,u) at hdiag
  change |fderiv ℝ (fderiv ℝ B.e) p q q - H (q,0) (q,0)| ≤ _
  rw [hdiag, show H (q,0) (q,0) - H (0,u) (0,u) - H (q,0) (q,0) =
    -H (0,u) (0,u) by ring, abs_neg,hagree]
  calc
    _ ≤ ‖T (W u)‖ * ‖W u‖ := abs_real_inner_le_norm _ _
    _ ≤ L * (B.bound * L) := mul_le_mul hnorm hinv (norm_nonneg _) hL
    _ = B.bound * L^2 := by ring


end QG.Scalar.Geometry.Dirichlet
