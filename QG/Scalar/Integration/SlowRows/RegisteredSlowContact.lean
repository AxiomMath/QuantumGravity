import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

/-! The translated pairing with a fixed bounded middle operator. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields
open private countOuterRow countOuterRow_continuous countMiddleTranslate countMiddleTranslate_norm
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private countSpatial countSpatial_continuous
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private countUnitary_continuous_apply
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage

set_option autoImplicit false

/-- The two translated outer rows yield an integrable pairing with the
conjugate of any fixed bounded middle operator. -/
theorem slow_contact_pair {H : Hilbert} (S : Sectors H) {hbar : ℝ} (hh : hbar ≠ 0)
    (A : Op H) (n m : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) {B : ℝ}
    (hMf : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ B) (hMg : ∀ i, ∀ᵐ k ∂volume, ‖g k i‖ ≤ B)
    (u v : H.E) :
    let L := countOuterRow S n hf u
    let R := countOuterRow S m hg v
    let P := countMiddleTranslate S hbar A
    Integrable (fun b => ⟪L b, P b (R b)⟫_ℂ) ∧
      ‖∫ b, ⟪L b, P b (R b)⟫_ℂ‖ ≤
        ‖A‖ * Real.sqrt (∫ b, ‖L b‖^2) * Real.sqrt (∫ b, ‖R b‖^2) := by
  intro L R P
  have hApply : Continuous (fun b => P b (R b)) :=
    countUnitary_continuous_apply (countSpatial_continuous S hbar)
      (A.continuous.comp
        (countUnitary_continuous_apply
          (fun w => (countSpatial_continuous S hbar w).comp continuous_neg)
          (countOuterRow_continuous S hh m hg v)))
  exact relativeEntry_countContact_pairing (norm_nonneg A)
    (relativeEntry_countPhysicalRow_sq S hh n hf hMf u).1
    (relativeEntry_countPhysicalRow_sq S hh m hg hMg v).1
    (ae_of_all _ (countMiddleTranslate_norm S hbar A)) hApply.aestronglyMeasurable

end QG.Scalar.Integration.RegisteredSplitting
