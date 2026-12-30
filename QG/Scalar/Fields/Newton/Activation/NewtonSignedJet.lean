import QG.Scalar.Fields.Newton.Activation.NewtonJetColumn
import QG.Scalar.Fields.Newton.Readings.NewtonJetLine

/-! A displaced expansion of a normalized factor of the signed Einstein
row, including the first variation of its actual scalar substitution. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

/-- One expansion before choosing an incident vector. The same line
gives the derivative tested against all smooth directions. The
imaginary estimate uses half the energy order of the left entry. -/
def NewtonSignedJet {H : Hilbert} (S : Sectors H) (c : Constants) (L : ℝ) (f : Amp)
    (T : Op H) (t : Amp → ℝ) (C : ℝ) : Prop :=
  let J := S.jointEnergy c.hbar 1
  let V := (S.displacement (L • f)).trans (S.scaling L)
  ∃ (D : Amp) (U Q Z : Module.End ℂ (movingEnergyCore J)),
    NewtonJetBounds V T L (t f) U Q Z C ∧ NewtonJetLine S f t D U C ∧
    ∀ v : movingEnergyCore J,
      |(⟪movingCorePower J 640 v, (Q v).val⟫_ℂ).im| ≤ C * ‖movingCorePower J 320 v‖^2

end QG.Scalar.Fields
