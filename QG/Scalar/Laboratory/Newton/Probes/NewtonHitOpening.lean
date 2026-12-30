import QG.Scalar.Laboratory.Newton.Probes.NewtonHitTests
import QG.Scalar.Fields.Newton.Spin.NewtonMomentumSmall
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! Position tests for a fixed incident label and for the physical
momentum loads in the opening theorem. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {D : Bool → NewtonLocalGroup c}

/-- The neighbourhood estimate applies at the fixed label itself.
Its weighted norm is eventually bounded by the allowed growing cutoff. -/
theorem NewtonHitTests.fixed (h : NewtonHitTests c s visible first stage K near D)
    {x : Amp} (hx : Amplitude x) (hw : ∀ j, Amplitude (weightAmp (labelWeight j) x))
    (he : Amplitude (toEnergy c x)) (hp : 0 < normAmp (toEnergy c x)) :
    ∀ᶠ L : ℝ in atTop,
      let E := completedSectors.jointEnergy c.hbar 1
      ∀ v, E.P (Iic (L^(1/8:ℝ))) v = v → ‖v‖ ≤ 1 →
        E.graphBound 16 v (L^(1/4:ℝ)) →
        NewtonRayPosition c s visible first stage K near D L x v := by
  let m := (pairAmp x (weightAmp (fun k => c.hbar * ‖k‖ + 1) x)).re
  let b := normAmp (toEnergy c x)^2
  have hb : 0 < b := pow_pos hp 2
  have hMoment : m + 1 ≤ |m| + 1 := by linarith only [le_abs_self m]
  obtain ⟨η, hη, hTest⟩ := h (toEnergy c x) he hp
  have hWeight : ∀ᶠ L : ℝ in atTop,
      normAmp (weightAmp (labelWeight 65) x) ≤ L^(1/4:ℝ) :=
    (tendsto_rpow_atTop (show 0 < (1/4:ℝ) by norm_num)).eventually_ge_atTop _
  filter_upwards [hTest (A := |m| + 1) (b := b) (B := b) (R := 1) (by positivity)
    hb hb le_rfl, hWeight] with L hFixed hLarge
  exact hFixed hx hw he (by simpa only [sub_self, normAmp_zero] using hη.le)
    (by simpa only [one_mul] using hLarge) hMoment le_rfl le_rfl

/-- The physical momentum pulse meets the opening position tests
for each sufficiently small positive strength. -/
theorem NewtonHitTests.momentum (h : NewtonHitTests c s visible first stage K near D) :
    ∀ a : Test, HasCompactSupport a → a ≠ 0 → ∀ᶠ α : ℝ in 𝓝[>] 0,
      let z := α • momentumPulse a
      ∀ᶠ L : ℝ in atTop,
        let E := completedSectors.jointEnergy c.hbar 1
        ∀ v, E.P (Iic (L^(1/8:ℝ))) v = v → ‖v‖ ≤ 1 →
          E.graphBound 16 v (L^(1/4:ℝ)) →
          NewtonRayPosition c s visible first stage K near D L (amplitude c.hbar z) v := by
  intro a _ ha
  filter_upwards [newton_momentum_small c (a := 1) zero_lt_one ha] with α hSmall
  intro z
  have he : Amplitude (energyData c z) :=
    (amplitude_norm_of_X (Canonical.CarrierLabels.smoothLabels c z 2)).1
  exact h.fixed (amplitude_valid c.quantum z) (fun j => weighted_amplitude_valid j c.quantum z)
    he hSmall.2.2.1

end QG.Scalar.Laboratory
