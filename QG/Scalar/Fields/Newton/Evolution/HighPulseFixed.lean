import QG.Scalar.Fields.Newton.Evolution.HighInactiveRadial
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredUpper
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyGraph

/-! The inactive pulse fixes both sides of the free-energy graph. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical Canonical.RadialDelay Scattering QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {pack : Packets x}
  {collision : CollisionData} {F : Factors x}

/-- The free-energy graph output has no wave on a window whenever its
input has none there. Both are fixed by the installed radial pulse. -/
theorem high_pulse_fixed_graph (R₀ : Canonical.RadialProduct.Data pack collision F)
    {u w : x.H.E} (hw : Graph x.F.energy.operator u w)
    (hExclude : ∀ m, ∀ᵐ q ∂volume, x.F.wave m u q ≠ 0 → q ∉ windowSet c R₀.d.windows m) :
    R₀.pulse.apply u = u ∧ R₀.pulse.apply w = w := by
  have hInput : ∀ m, ∀ᵐ q ∂volume, q ∈ windowSet c R₀.d.windows m → x.F.wave m u q = 0 := by
    intro m
    filter_upwards [hExclude m] with q hq hWindow
    by_contra hNonzero
    exact hq hNonzero hWindow
  have hWave := (fock_energy_graph_wave x.F freqMeas u w).mp hw
  refine ⟨rareReturn_outgoing_pulse_fixes_off_windows R₀.pulse hInput, ?_⟩
  apply rareReturn_outgoing_pulse_fixes_off_windows R₀.pulse
  intro m
  filter_upwards [hInput m, hWave m] with q hq hEnergy hWindow
  rw [hEnergy, hq hWindow, smul_zero]

/-- When the inactive column also avoids the pulse windows, radial
transport of the free graph needs no pulse factors on either side. -/
theorem high_inactive_fixed_radial (R₀ : Canonical.RadialProduct.Data pack collision F) (k : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ d > (0 : ℝ), ∀ v w : x.H.E,
      let A := R₀.upper.fit.flat
      (∀ s, MeasurableSet s → A.P s v = x.F.charge.P s v) →
      x.F.energy.P (Icc (d/2) (2*d)) v = v →
      Graph x.F.energy.operator v w →
      (∀ m, ∀ᵐ q ∂volume, x.F.wave m v q ≠ 0 → q ∉ windowSet c R₀.d.windows m) →
        ∃ z, Graph x.F.energy.operator (F.radial v) z ∧
          ‖z-F.radial w‖ ≤ K * ((d/2)^k)⁻¹ * ‖v‖ := by
  obtain ⟨K, hK, hRadial⟩ := high_inactive_radial R₀ k
  refine ⟨K, hK, ?_⟩
  intro d hd v w A hOutside hBand hw hExclude
  obtain ⟨hvFixed, hwFixed⟩ := high_pulse_fixed_graph R₀ hw hExclude
  obtain ⟨z, hz, hzN⟩ := hRadial d hd v w hOutside hBand hw
  let V := R₀.pulse.apply.symm.trans F.radial
  have hFix (q : x.H.E) (hq : R₀.pulse.apply q = q) : V q = F.radial q := by
    have hInverse : R₀.pulse.apply.symm q = q :=
      (congrArg (fun b : x.H.E => R₀.pulse.apply.symm b) hq).symm.trans
        (R₀.pulse.apply.symm_apply_apply q)
    exact congrArg (fun b : x.H.E => F.radial b) hInverse
  change Graph x.F.energy.operator (V v) z at hz
  change ‖z-V w‖ ≤ _ at hzN
  rw [hFix v hvFixed] at hz
  rw [hFix w hwFixed] at hzN
  exact ⟨z, hz, hzN⟩

end QG.Scalar.Fields
