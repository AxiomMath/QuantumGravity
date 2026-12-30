import QG.ScalarModel.Observables
import QG.Scalar.Laboratory.Newton.Densities.NewtonWindowTranslation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The first two center derivatives of a compact physical window. -/

noncomputable section

open scoped BoundedContinuousFunction

namespace QG.Scalar.Laboratory

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

private def boundedWindow {F : Type*} [NormedAddCommGroup F]
    {f : Space3 → F} (hf : Continuous f) (hSupport : HasCompactSupport f) : Space3 →ᵇ F :=
  let hBound := (hSupport.isCompact_range hf).isBounded.exists_norm_le
  BoundedContinuousFunction.ofNormedAddCommGroup f hf hBound.choose
    (fun p => hBound.choose_spec _ (Set.mem_range_self p))

private theorem hasFDerivAt_neg_postcomp {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X → Y} {D : X →L[ℝ] Y} {b : X}
    (hd : HasFDerivAt f (-D) b) (A : Y →L[ℝ] Z) :
    HasFDerivAt (fun x => -(A (f x))) (A.comp D) b := by
  have h := (A.hasFDerivAt.comp b hd).neg
  change HasFDerivAt (fun x => -(A (f x))) (-(A.comp (-D))) b at h
  simpa only [ContinuousLinearMap.comp_neg, neg_neg] using h

set_option backward.isDefEq.respectTransparency false in
/-- A compact `C³` window and its first two center derivatives are realized
in the supremum norm, with the pointwise chain-rule signs. -/
theorem newton_window_translation_jets {g : Space3 → ℝ} (hg : ContDiff ℝ 3 g)
    (hSupport : HasCompactSupport g) :
    ∃ (T : Space3 → (Space3 →ᵇ ℝ))
      (J : Space3 → Space3 →L[ℝ] (Space3 →ᵇ ℝ))
      (H : Space3 → Space3 →L[ℝ] Space3 →L[ℝ] (Space3 →ᵇ ℝ)),
      (∀ b, HasFDerivAt T (J b) b) ∧ (∀ b, HasFDerivAt J (H b) b) ∧
      (∀ b p, T b p = g (p - b)) ∧
      (∀ b v p, J b v p = -fderiv ℝ g (p - b) v) ∧
      (∀ b v w p, H b v w p = fderiv ℝ (fderiv ℝ g) (p - b) v w) := by
  have hg₁ : ContDiff ℝ 2 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ g)) := hg₁.fderiv_right (by norm_num)
  let G := boundedWindow hg.continuous hSupport
  let G₁ := boundedWindow hg₁.continuous (hSupport.fderiv ℝ)
  let G₂ := boundedWindow hg₂.continuous ((hSupport.fderiv ℝ).fderiv ℝ)
  let Eval : (Space3 →ᵇ (Space3 →L[ℝ] ℝ)) →L[ℝ] (Space3 →L[ℝ] (Space3 →ᵇ ℝ)) :=
    newtonWindowEvalField
  let J (b : Space3) := -Eval (newtonWindowTranslate G₁ b)
  let H (b : Space3) := Eval.comp (newtonWindowEvalField (newtonWindowTranslate G₂ b))
  have hG (p : Space3) : HasFDerivAt G (G₁ p) p :=
    (hg.differentiable (by norm_num) p).hasFDerivAt
  have hG₁ (p : Space3) : HasFDerivAt G₁ (G₂ p) p :=
    (hg₁.differentiable (by norm_num) p).hasFDerivAt
  have hUniform₁ : UniformContinuous G₁ :=
    (hSupport.fderiv ℝ).uniformContinuous_of_continuous hg₁.continuous
  have hUniform₂ : UniformContinuous G₂ :=
    ((hSupport.fderiv ℝ).fderiv ℝ).uniformContinuous_of_continuous hg₂.continuous
  refine ⟨newtonWindowTranslate G, J, H,
    hasFDerivAt_newtonWindowTranslate hG hUniform₁, ?_, fun _ _ => rfl, ?_, ?_⟩
  · intro b
    exact hasFDerivAt_neg_postcomp (X := Space3) (Y := Space3 →ᵇ (Space3 →L[ℝ] ℝ))
      (Z := Space3 →L[ℝ] (Space3 →ᵇ ℝ)) (hasFDerivAt_newtonWindowTranslate hG₁ hUniform₂ b) Eval
  · intro b v p
    rfl
  · intro b v w p
    rfl

end QG.Scalar.Laboratory
