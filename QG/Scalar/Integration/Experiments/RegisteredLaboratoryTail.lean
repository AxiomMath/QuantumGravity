import QG.Scalar.Integration.Propagation.RegisteredImpulseExchange
import QG.Scalar.Integration.Experiments.RegisteredDatedFloor
import QG.Scalar.Measurements.Laboratory.MotionEscape
import QG.Scalar.Laboratory.NewtonBindingTail

noncomputable section

open Filter

namespace QG.Scalar.Integration.Marked

open ScalarModel Witness Boson Scattering QG.Scalar.Measurements.Laboratory
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (UpperMesh)
open private square_interval from QG.Scalar.Integration.Experiments.RegisteredDatedFloor
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

set_option backward.isDefEq.respectTransparency false in
/-- Installing the laboratory exchange preserves the marked field tail.
One free-energy interval works for all six factors at the eventual table floor. -/
theorem eventually_laboratory_tail (c : Constants) {J b : ℝ} (hJ : 0 < J) (hb : 0 < b) :
    ∃ e > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ {τ : ℝ} {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
      (T : QG.Scalar.Binding.PrivateBinding.Table sched N) (Q I : FactorMap (elementaryBoundary c)),
      I.map = LinearIsometryEquiv.refl ℂ completedHilbert.E →
      RadialRegistration.FieldTail Q I (QG.Scalar.Binding.PrivateBinding.bind T) I I I →
      (∀ v, boundedEnergy (base c) b v → Q.map v = v) →
    ∀ {P₁ P₂ : ℕ → JointPrice} {M : UpperMesh}
      (lab : ElementaryPlan c P₁ P₂) (bins : ∀ j, lab.start ≤ j → Bins M j),
    let V := I.trans (lab.factor bins)
    RadialRegistration.FieldTail Q V (QG.Scalar.Binding.PrivateBinding.bind T) I I I ∧
      ∀ Y ∈ [I.map, I.map, I.map.symm, (QG.Scalar.Binding.PrivateBinding.bind T).map, V.map, Q.map],
        ∀ v, boundedEnergy (base c) e v → Y v = v := by
  obtain ⟨e, ⟨he, hmin⟩, interval⟩ := square_interval c hJ (lt_min hb (mass_pos (c := c)))
  refine ⟨e, he, (SquareCap.eventually_markedRows c (Real.sqrt (J / 2)) (Real.sqrt_nonneg _)).mono ?_⟩
  intro N hN τ sched T Q I hI tail outer P₁ P₂ M lab bins V
  constructor
  · have escape := tail.escape.trans
      (FieldCutEscape.of_displacement (U := lab.motion bins) (lab.motion_escape bins))
    rw [← LinearIsometryEquiv.trans_assoc] at escape
    refine ⟨tail.low, ?_, tail.outer, escape, tail.free, tail.split⟩
    intro v hv
    have he : QG.Scalar.Binding.BindingChainAssembly.lowNumber (base c) v = v := by
      unfold QG.Scalar.Binding.BindingChainAssembly.lowNumber
      simpa only [finiteCount, Nat.cast_ofNat] using hv
    exact (congrArg (lab.motion bins) ((tail.place v hv).trans he.symm)).trans
      ((lab.motion_low bins v).trans he)
  · intro Y hY v hv
    have hId : I.map v = v := DFunLike.congr_fun hI v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hId
    · exact hId
    · exact I.map.symm_apply_eq.mpr hId.symm
    · exact (hN T (interval v hv)).2.2.2
    · change (lab.factor bins).map (I.map v) = v
      rw [hId]
      exact RegisteredImpulse.exchange lab bins v
        (boundedEnergy_mono (hmin.trans (min_le_right b c.mass)) hv)
    · exact outer v (boundedEnergy_mono (hmin.trans (min_le_left b c.mass)) hv)

end QG.Scalar.Integration.Marked
