import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuterColumns
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardImpulse
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulse

/-! The signed actual shear impulse as a shell step on the physical base. -/

noncomputable section

open Filter Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

open private shell_hard_impulse_frequency from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardImpulse

def ShiftPhysicalImpulsePropagation (c : Constants) (H : ℝ) (A : Shear c) (f : Amp) : Prop :=
  (∀ {C ρ ρ' θ θ' δ α β η N : ℝ}, 1 ≤ C → 0 ≤ ρ → ρ < ρ' → ρ' < θ/10 →
    0 < θ → θ < θ' → 0 < δ → α < 1/2 → 1/8 < β → 0 < η → 0 ≤ N →
    ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop, ∀ {L t : ℝ}, 1 ≤ L → |t| ≤ 1 →
      L ≤ d^(1/δ) → 1+L*t^2 ≤ d^(1-2*θ') → ∀ (B : WhiteBasis),
      let U := A.W completedSectors B (dilate L ((L*t) • f))
      let loss := if d ≤ L^8 then ρ' else ρ
      ∀ sign : Bool, ShiftOuterStep c H (if sign then U else U.symm) (K*d^(-N))
        (ShiftOuterFilling c C C d ρ θ' α β)
        (ShiftOuterFilling c (4*C) (4*C) d loss θ (α+η) (β-η))) ∧
  (∀ {C C₀ θ θ' δ N : ℝ}, 1 ≤ C₀ → 0 < θ → θ < θ' → 0 < δ → 0 ≤ N →
    ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop, ∀ {L t : ℝ}, 1 ≤ L → |t| ≤ 1 →
      L ≤ d^(1/δ) → 1+L*t^2 ≤ d^(1-2*θ') → ∀ (B : WhiteBasis),
      let U := A.W completedSectors B (dilate L ((L*t) • f))
      ∀ sign : Bool, ShiftOuterStep c H (if sign then U else U.symm) (K*d^(-N))
        (ShiftOuterHard c C C₀ d θ') (ShiftOuterHard c C C₀ d θ))

theorem sharp_shift_shell_physical_impulse {c : Constants} (A : Shear c) {f : Amp}
    (hf : Annular f) (H : ℝ) :
    ∃ H' ≥ max H (1 : ℝ), ShiftPhysicalImpulsePropagation c H' A f := by
  obtain ⟨r, R, hr, hrR, hBand⟩ := hf.2.2
  have hR : 0 ≤ R := hr.le.trans hrR.le
  let E := c.length*(2*(1+R)*(3+2/r))
  let H' := max (max H 1) E
  have hAnn {L : ℝ} (hL : 1 ≤ L) {I : Set ℝ} (hI : I ⊆ Ioi H') :
      ∀ k ∈ impulseAnnulus r R L, ∀ e ∈ I, frequency c k < e :=
    fun k hk e he => ((shell_hard_impulse_frequency hr hL k hk hR).trans (le_max_right _ _)).trans_lt (hI he)
  refine ⟨H', le_max_left _ _, ?_, ?_⟩
  · intro C ρ ρ' θ θ' δ α β η N hC hρ hρGap hρSmall hθ hGap hδ hα hβ hη hN
    obtain ⟨K, hK, h⟩ := sharp_shift_shell_impulse (x := base c) A completedSectors rfl hf hr hR hBand
      hC hρ hρGap hρSmall hθ hGap hδ hα hβ hη hN
    refine ⟨K, hK, h.mono fun d hd L t hL ht hLd hShift B sign v hv => ?_⟩
    obtain ⟨y, hn, he, hy, hTT⟩ := hd hL ht hLd hShift B v hv sign
    refine ⟨y, hn, ?_, hy, fun hI hSub p => hTT hI (hAnn hL hSub) p⟩
    cases sign <;> exact he
  · intro C C₀ θ θ' δ N hC₀ hθ hGap hδ hN
    obtain ⟨K, hK, h⟩ := sharp_shift_shell_hard_impulse (x := base c) A completedSectors rfl hf hr hR hBand
      (C := C) hC₀ hθ hGap hδ hN
    refine ⟨K, hK, h.mono fun d hd L t hL ht hLd hShift B sign v hv => ?_⟩
    obtain ⟨y, hn, he, hy, hTT⟩ := hd hL ht hLd hShift B v hv sign
    refine ⟨y, hn, ?_, hy, fun hI hSub p => hTT hI (hAnn hL hSub) p⟩
    cases sign <;> exact he

end QG.Scalar.Dynamics.Radiation
