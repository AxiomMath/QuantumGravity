import QG.Scalar.Fields.Newton.Activation.NewtonJetSplit

/-! The centred one-step estimate for the factors of the signed
Einstein word. Each fixed target order can use its own approximation. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- The label order covers the joint graph, Stone insertion and the
orders used in the scalar Newton comparison. -/
def shortOrder (m : ℕ) : ℕ := 64*(m+1)+322

/-- Joint weight at the split used for the ordered products. -/
def shortWeight {H : Hilbert} (J : Spectrum H) (L : ℝ) (m : ℕ) (v : movingEnergyCore J) : ℝ :=
  L⁻¹ ^ m * ‖movingCorePower J (32*m) v‖

/-- On the displaced frame, the scalar-subtracted factor gains one
joint weight. The error is measured after applying the physical factor.
Both estimates cost the same weight on the incident vector. -/
structure ShortJet {H : Hilbert} (J : Spectrum H) (V : Unitary H H) (T : Op H)
    (L b : ℝ) (m : ℕ) (C : ℝ) : Prop where
  op : ‖T‖ ≤ C
  scalar : |b| ≤ C
  step : ∀ v : movingEnergyCore J, ∃ w : movingEnergyCore J,
    ‖T (V v.val) - (b • V v.val + V w.val)‖ ≤ C * shortWeight J L (m+1) v ∧
    shortWeight J L m w ≤ C * shortWeight J L (m+1) v

end QG.Scalar.Fields
