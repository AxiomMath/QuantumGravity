import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredUpper
import QG.Scalar.Scattering.Delay.DelayPulsePowers
import QG.Boson.Free

/-! Interpolation of the free-energy graph on the actual radial pulse difference. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Recognition Canonical Scattering QG.Spectral
open private delayPhysicalPulse_energyBound from QG.Scalar.Scattering.Delay.DelayPulsePowers

set_option autoImplicit false

variable {c : Constants} {x : Realized c}
variable {pack : Packets x} {collision : CollisionData} {F : Factors x}

/-- The first free-energy graph on the actual pulse difference is bounded
by the difference norm and the second shifted energy graph of the input. -/
theorem newton_pulse_power (R : RadialProduct.Data pack collision F) :
    ∃ C ≥ (0 : ℝ), ∀ {u z : x.H.E}, Graph (x.F.energy.power 2) u z →
      let d := R.pulse.apply u - u
      ∃ y, Graph x.F.energy.operator d y ∧ ‖y‖ ^ 2 ≤ C * ‖d‖ * ‖z‖ := by
  obtain ⟨K, hK, hPulse⟩ :=
    delayPhysicalPulse_energyBound pack collision R.d R.ϑ false 2 (by norm_num)
  have hE : x.F.energy.nonnegative := (Boson.freeOrbit x.F c.quantum).positive
  refine ⟨K + 1, by positivity, ?_⟩
  intro u z hz d
  have hBound : x.F.energy.graphBound 2 (R.pulse.apply u) (K * ‖z‖) := by
    rw [rareReturn_outgoing_pulse_apply_eq R.pulse, delayCanonicalPulse_apply]
    exact hPulse u z hz
  obtain ⟨w, hw, hwBound⟩ := hBound
  have hSecond : Graph (x.F.energy.power 2) d (w - z) := graphSub hw hz
  have hZero : Graph (x.F.energy.power 0) d d := (powerZero _ _ _).2 rfl
  obtain ⟨v, hv, hvBound⟩ := powerMidpoint hE (by norm_num : (0 : ℝ) ≤ 2) hZero hSecond
  have hFirst : Graph (x.F.energy.power 1) d v := by
    simpa only [show ((0 : ℝ) + 2) / 2 = 1 by norm_num] using hv
  have hCompare : ∀ᵐ e ∂x.F.energy.law d, ‖freq e‖ ≤ 1 * ‖powerSymbol 1 e‖ := by
    filter_upwards [positiveAE hE d] with e he
    simp only [freq, powerSymbol, Real.rpow_one, Complex.norm_real, one_mul,
      Real.norm_of_nonneg he, Real.norm_of_nonneg (add_nonneg zero_le_one he)]
    exact le_add_of_nonneg_left zero_le_one
  obtain ⟨y, hy, hyBound⟩ := graphOfDomination freqMeas (powerMeas 1) hFirst zero_le_one hCompare
  refine ⟨y, hy, ?_⟩
  calc
    ‖y‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by simpa only [one_mul] using hyBound) 2
    _ ≤ ‖d‖ * ‖w - z‖ := hvBound
    _ ≤ ‖d‖ * ((K + 1) * ‖z‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [add_mul, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add_left hwBound _)
    _ = (K + 1) * ‖d‖ * ‖z‖ := by ring

end QG.Scalar.Fields
