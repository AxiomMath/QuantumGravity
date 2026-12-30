import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSeedStep
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPatch
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellFreeMaps

/-! Composition of ordinary shell steps with the marked hard patch. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {H H' : ℝ}
    {U V : ℝ → ℝ → Unitary completedHilbert completedHilbert}

namespace ShiftMarkedStep

variable {Q : ℝ → ℝ → SpinShellObservable Prop → Prop}

theorem threshold (h : ShiftMarkedStep c H Q U) (hH : H ≤ H') : ShiftMarkedStep c H' Q U := by
  intro C C₀ θ θ' δ N hC hC₀ hθ hGap hθ' hδ hN
  obtain ⟨K,hK,hs⟩ := h hC hC₀ hθ hGap hθ' hδ hN
  exact ⟨K,hK,hs.mono fun _ hd _ _ hl ht hLd hc P hP => (hd hl ht hLd hc P hP).threshold hH⟩

theorem trans (h : ShiftMarkedStep c H Q U) (g : ShiftMarkedStep c H Q V) :
    ShiftMarkedStep c H Q (fun L t => (U L t).trans (V L t)) := by
  intro C C₀ θ θ' δ N hC hC₀ hθ hGap hθ' hδ hN
  let a := (θ+θ')/2
  have ha : θ < a := by dsimp [a]; linarith
  have ha' : a < θ' := by dsimp [a]; linarith
  obtain ⟨K,hK,h₁⟩ := h hC hC₀ (hθ.trans ha) ha' hθ' hδ hN
  obtain ⟨M,hM,h₂⟩ := g hC hC₀ hθ ha (ha'.trans hθ') hδ hN
  refine ⟨K+M,add_nonneg hK hM,?_⟩
  filter_upwards [h₁,h₂,eventually_ge_atTop (1:ℝ)] with d h₁ h₂ hd
  intro L t hL ht hLd hc P hP
  have hc' := hc.trans (Real.rpow_le_rpow_of_exponent_le hd (show 1-2*θ' ≤ 1-2*a by linarith))
  rw [add_mul]
  exact (h₁ hL ht hLd hc P hP).trans (V := V L t) (h₂ hL ht hLd hc' P hP)
    (mul_nonneg hM (Real.rpow_nonneg (zero_le_one.trans hd) _))

end ShiftMarkedStep

/-- The hard patch test uses exactly the hard-only variables of the first row. -/
def ShiftTagged (c : Constants) (H : ℝ) (U : ℝ → ℝ → Unitary completedHilbert completedHilbert) :
    Prop :=
  ShiftMarkedStep c H (fun C d => ShiftExterior c (impulseHardThreshold C d)) U

/-- The two geometrical descriptions on exceptional inputs, including the patch. -/
def ShiftShellMotion (c : Constants) (U : ℝ → ℝ → Unitary completedHilbert completedHilbert) : Prop :=
  ∃ H, ShiftNormalStep c H U ∧ ShiftTagged c H U

theorem ShiftShellMotion.trans (h : ShiftShellMotion c U) (g : ShiftShellMotion c V) :
    ShiftShellMotion c (fun L t => (U L t).trans (V L t)) := by
  obtain ⟨A,h₁,h₂⟩ := h
  obtain ⟨B,g₁,g₂⟩ := g
  exact ⟨max A B,ShiftNormalStep.trans (h₁.threshold (le_max_left A B))
      (g₁.threshold (le_max_right A B)),
    ShiftMarkedStep.trans (ShiftMarkedStep.threshold h₂ (le_max_left A B))
      (ShiftMarkedStep.threshold g₂ (le_max_right A B))⟩

end QG.Scalar.Dynamics.Radiation
