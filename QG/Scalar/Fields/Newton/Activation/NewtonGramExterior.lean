import QG.Scalar.Fields.Transfers.MovingOrderedWaitSelectedStrongGuard
import QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass
import QG.Scalar.Integration.SlowRows.RegisteredOrderedGuards

/-! The ordered Gram shell with the physical mass and strong activation factors. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Recognition QG.Spectral QG.Scalar.Scattering
open Canonical.CellRegion Canonical.RadialDelay
open QG.Scalar.Laboratory (faceFockSectors)
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private trialOrderedExterior trialOrderedExterior_commute
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramShell

set_option autoImplicit false

/-- With zero upper cut the exterior on each side of the ordered Gram shell
is the mass gate times the physical strong guard. -/
theorem newton_gram_exterior {c : Constants} {M : UpperMesh} {x : Realized c}
    {d : Design c M} {a : ℝ} {m : ℕ} (A : Canonical.CellRegion.Data x d.windows a m)
    (i : ℕ) {ζ : ℝ → ℝ} (hζ : Measurable ζ) (σ : ℝ) (T : Op x.H) :
    let G := movingOrderedWait_strongGuard (faceFockSectors x.F)
      d A.profiles a A.carrierStart i ζ hζ
    let D := movingOrderedWaitMassGate x i σ (cut := fun _ => 0) measurable_const
      (movingOrderedWaitTaylorMassProfile c a) movingOrderedWaitHardCapProfile
    trialOrderedGramShell x hζ d A i T = scale i • ((D * G) * T * (D * G)) := by
  intro G D
  let cut : Space3 → ℝ := fun _ => 0
  have hcut : Measurable cut := measurable_const
  let P := movingOrderedWaitAbsentUpper x hcut
  have hP : P = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    change P v = v
    apply wave_extensionality x.F
    intro n
    let W := sharpAdditiveObservable (movingUpperEnergyWeight c.hbar cut)
      (movingUpperEnergyWeight_measurable c.hbar hcut)
    filter_upwards [W.spectral_event (fockCoordinates x.F) ({0} : Set ℝ)
      (measurableSet_singleton 0) n v] with k hk
    change x.F.wave n (P v) k =
      (if (∑ j, movingUpperEnergyWeight c.hbar cut (k j)) ∈ ({0} : Set ℝ)
        then x.F.wave n v k else 0) at hk
    simpa [movingUpperEnergyWeight, cut] using hk
  let f (t : ℝ) : ℂ := (movingOrderedWaitTaylorMassProfile c a (t / scale i) : ℂ)
  have hD : D = x.F.energy.bounded f := by
    have h := movingOrderedWaitTaylorMassGate_absentUpper x i (σ := σ) A.a_pos hcut
    change D * P = x.F.energy.bounded f * P at h
    simpa only [hP, mul_one] using h
  have hf : IsBoundedBorel f := by
    refine ⟨((movingOrderedWaitTaylorMassProfile_measurable c a).comp
      (measurable_id.div_const _)).complex_ofReal, 2 / a, fun t => ?_⟩
    change ‖(movingOrderedWaitTaylorMassProfile c a (t / scale i) : ℂ)‖ ≤ 2 / a
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact movingOrderedWaitTaylorMassProfile_bound c A.a_pos _
  have hDG : Commute G D := by
    rw [hD, ← QG.Scalar.Integration.orderedShell_sectorEnergy_bounded x.F hf]
    exact movingOrderedWait_strongGuard_commutes (faceFockSectors x.F)
      d A.profiles a A.carrierStart i ζ hζ hf
  let B := trialOrderedStrongGuard x a (scale i) hζ
  let V := movingOrderedWaitActivation x d A.profiles a A.carrierStart i
  let L := trialSoftMultiplier x d A.profiles a A.carrierStart i
  have hG : G = B * V :=
    movingOrderedWait_strongGuard_factor x d A.profiles a A.carrierStart i hζ
  have hL : L = V * D := by
    rw [hD]
    exact movingOrderedWaitTaylorExterior_factor x d A.profiles a A.carrierStart i A.a_pos
  have hExterior : trialOrderedExterior x hζ d A i = D * G := calc
    _ = L * B := rfl
    _ = B * L := (trialOrderedExterior_commute x hζ d A i).eq
    _ = B * (V * D) := congrArg (B * ·) hL
    _ = G * D := by rw [← mul_assoc, ← hG]
    _ = D * G := hDG.eq
  unfold trialOrderedGramShell
  rw [hExterior]

end QG.Scalar.Fields
