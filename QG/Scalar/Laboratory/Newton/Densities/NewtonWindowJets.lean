import QG.Scalar.Laboratory.Newton.Densities.NewtonWindowLocalize
import QG.Scalar.Laboratory.Newton.Densities.NewtonWindowTranslationJets
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterMultiplier

/-! Transport the physical window's center derivatives to the strong phase. -/

noncomputable section

open MeasureTheory Set Metric
open scoped BoundedContinuousFunction

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow Geometry.Dirichlet

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

private abbrev Window := Space3 →ᵇ ℝ
private abbrev FreePhase := ↥freeSpace
private abbrev WindowDirection := Space3 →L[ℝ] Window
private abbrev PhaseDirection := Space3 →L[ℝ] FreePhase

private local instance : NormedAddCommGroup WindowDirection := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ WindowDirection := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup PhaseDirection := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ PhaseDirection := ContinuousLinearMap.toNormedSpace

private theorem hasFDerivAt_postcomp {D E F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : D → E} {f' : D →L[ℝ] E} {b : D}
    (P : E →L[ℝ] F) (hf : HasFDerivAt f f' b) :
    HasFDerivAt (fun a => P (f a)) (P.comp f') b :=
  P.hasFDerivAt.comp b hf

set_option backward.isDefEq.respectTransparency false in
/-- The installed localizer at a fixed order-two input has the two center
jets given by its original tapers and the differentiated scaled window. -/
theorem newton_window_position_jets {η θ θ' : Space3 → ℝ} {A R : ℝ}
    (L : TrialEinsteinCenterOperators η θ θ' A R)
    (hA : 0 < A) (hη : ContDiff ℝ 3 η) (hηSupport : HasCompactSupport η)
    (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθR : ∀ k ∉ closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1)
    (hθ'R : ∀ k ∉ closedBall (0 : Space3) R, θ' k = 0)
    {y : Amp} (hy : X 2 y) : Nonempty (TrialEinsteinWindowPositionJets L hy) := by
  let g (s : Space3) := η (A⁻¹ • s)
  have hg : ContDiff ℝ 3 g := hη.comp (contDiff_id.const_smul A⁻¹)
  have hg₁ : ContDiff ℝ 2 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ g)) := hg₁.fderiv_right (by norm_num)
  have hgSupport : HasCompactSupport g := hηSupport.comp_smul (inv_ne_zero hA.ne')
  obtain ⟨W, J, H, hW, hJ, hValue, hFirst, hSecond⟩ :=
    newton_window_translation_jets hg hgSupport
  obtain ⟨T, hLocalize⟩ := newton_window_localize hθ hθ₁ hθR hθ' hθ'₁ hθ'R hy
  let P : WindowDirection →L[ℝ] PhaseDirection :=
    ContinuousLinearMap.compL ℝ Space3 Window FreePhase T
  have hEq : (fun b => L.localize b (trialStrongPoint hy)) = fun b => T (W b) := by
    funext b
    obtain ⟨_, hOriginal, _⟩ := L.localize_apply b hy
    obtain ⟨_, hWindow⟩ := hLocalize g hg.continuous.measurable
      (hg.continuous.integrable_of_hasCompactSupport hgSupport) b (W b) (hValue b)
    exact hOriginal.symm.trans hWindow
  refine ⟨⟨fun b => P (J b), fun b => P.comp (H b), ?_, ?_, ?_, ?_⟩⟩
  · intro b
    rw [hEq]
    exact hasFDerivAt_postcomp (D := Space3) (E := Window) (F := FreePhase) T (hW b)
  · intro b
    exact hasFDerivAt_postcomp (D := Space3) (E := WindowDirection) (F := PhaseDirection) P (hJ b)
  · intro b v
    let g₁ (p : Space3) := -(fderiv ℝ g p v)
    have hCont : Continuous g₁ := (hg₁.continuous.clm_apply continuous_const).neg
    have hSupport : HasCompactSupport g₁ := (hgSupport.fderiv_apply ℝ v).neg
    exact hLocalize g₁ hCont.measurable (hCont.integrable_of_hasCompactSupport hSupport)
      b (J b v) (hFirst b v)
  · intro b v w
    let g₂ (p : Space3) := fderiv ℝ (fderiv ℝ g) p v w
    have hCont : Continuous g₂ := (hg₂.continuous.clm_apply continuous_const).clm_apply continuous_const
    have hSupport : HasCompactSupport g₂ :=
      ((hgSupport.fderiv ℝ).fderiv_apply ℝ v).comp_left (g := fun D : Space3 →L[ℝ] ℝ => D w) rfl
    exact hLocalize g₂ hCont.measurable (hCont.integrable_of_hasCompactSupport hSupport)
      b (H b v w) (hSecond b v w)

end QG.Scalar.Laboratory
