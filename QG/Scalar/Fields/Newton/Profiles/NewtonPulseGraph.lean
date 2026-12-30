import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
import QG.Scalar.Fields.Newton.Profiles.NewtonPulseBands
import QG.Scalar.Fields.Newton.Profiles.NewtonPulseDisplacement
import QG.Scalar.Fields.Newton.Profiles.NewtonPulseOutside
import QG.Scalar.Fields.Newton.Profiles.NewtonPulsePower
import QG.Scalar.Fields.Newton.Profiles.NewtonPulseRates

/-! Removing the cancelling pulse in the first applied graph at a positive centre. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical QG.Spectral

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x}

set_option maxHeartbeats 1100000 in
/-- On an energy-coordinate neighbourhood chosen before the scale, the
pulse changes the column by at most L⁻¹⁰ and the applied trial energy by
at most L⁻⁴, relative to the order-sixteen incident energy graph. -/
theorem newton_pulse_graph (R : RadialProduct.Data pack collision F)
    (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    {p : Amp} (hp : Amplitude p) (hpNorm : 0 < normAmp p) :
    ∃ r > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ {f : Amp}, Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r →
        normAmp (weightAmp (labelWeight 4) f) ≤ L^(1/4 : ℝ) →
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
        ∀ {v z : x.H.E}, Graph ((S.fock c.hbar).energy.power 16) v z →
        let u := S.scaling L (S.displacement (L • f) v)
        let d := R.pulse.apply u - u
        ‖d‖ ≤ (L^10)⁻¹ * ‖z‖ ∧
          ∃ y, Graph (R.upper.fit.flat.mult fun q => (q.1 : ℂ)) d y ∧ ‖y‖ ≤ (L^4)⁻¹ * ‖z‖ := by
  obtain ⟨I,b,C,r,hb,hC,hr,hI,hLo,hSep,hTest⟩ := newton_energy_annuli c hp hpNorm
  obtain ⟨K,hK,hBands⟩ := newton_pulse_bands R S hFree hb hC 16
  obtain ⟨A,hA,hPower⟩ := newton_pulse_power R
  obtain ⟨M,hM,hDisp⟩ := newton_pulse_displacement c S
  refine ⟨r,hr,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), hBands, newton_pulse_rates hK hA hM]
    with L hL hBand hRate
  intro f hf hfW hE hClose h₄ h₁₇ v z hz u d
  obtain ⟨hMin,hMax,hMass⟩ := hTest f hf hE hClose
  have hTail := hBand I hI hLo hSep hf hfW hMin hMax hMass hz
  obtain ⟨k,hk,hkN⟩ := powerMono (S.energyScale c.quantum).nonnegative
    (by norm_num : (2:ℝ) ≤ 16) hz
  have hSecond : x.F.energy.graphBound 2 u (M * L^3 * ‖k‖) := by
    rw [hFree]
    exact hDisp L hL hf (hfW 4) h₄ hk
  obtain ⟨w,hw,hwN⟩ := hSecond
  obtain ⟨y,hy,hNorm⟩ := hPower hw
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hMid : ‖y‖^2 ≤ A * ‖d‖ * (M * L^3 * ‖z‖) :=
    hNorm.trans (mul_le_mul_of_nonneg_left
      (hwN.trans (mul_le_mul_of_nonneg_left hkN (by positivity))) (by positivity))
  obtain ⟨h₀,h₁⟩ := hRate _ ‖d‖ ‖y‖ ‖z‖ (Real.sqrt_nonneg _) h₁₇
    (norm_nonneg _) (norm_nonneg _) hTail hMid
  exact ⟨h₀,y,newton_pulse_outside R u y hy,h₁⟩

end QG.Scalar.Fields
