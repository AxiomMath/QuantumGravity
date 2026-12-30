import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyRange
import QG.Scalar.Fields.Newton.Profiles.NewtonPulseBands

/-! A common estimate on the displaced columns used in both Newton tests. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition

set_option autoImplicit false

/-- Uniformly near each compact positive set of energy centres, the
additional factors move every fitted column on the growing graph ball
by at most the incident cutoff error. The same bound holds in reverse. -/
def NewtonSoftAction {H : Hilbert} (c : Constants) (S : Sectors H) (V : Unitary H H) : Prop :=
  ∀ P : Set Amp, (∀ p ∈ P, Amplitude p ∧ 0 < normAmp p) → IsCompact (ampLp '' P) →
    ∃ r > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P, ∀ {f : Amp},
      Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r →
      Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
      ∀ {v : H.E}, (S.fock c.hbar).energy.graphBound 16 v (L^(1/4:ℝ)) →
        let u := S.scaling L (S.displacement (L • f) v)
        ‖V u - u‖ ≤ L⁻¹ ∧ ‖V.symm u - u‖ ≤ L⁻¹

end QG.Scalar.Laboratory
