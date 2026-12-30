import QG.Scalar.Laboratory.Controls.LabFrameSynthesis
import QG.Canonical.BlackHoles.BodyPlacement

/-! Support conditions that force an input to vanish under the labelled selector. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab ScalarModel.BH
open QG.Canonical
open private labelSectors from QG.Scalar.Laboratory.Controls.LabFrameSynthesis

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j m : ℕ}

/-- The forty marked coordinates of any selected mode are distinct. -/
theorem multiplier_count_ge_forty {k : Shell m} {a : Spins m} (h : multiplier c j k a) :
    40 ≤ m := by
  obtain ⟨b, _⟩ := h
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective b b.injective

/-- Every selected leg at frequency at least one belongs to the scalar marks. -/
theorem multiplier_scalar_of_frequency_ge_one {k : Shell m} {a : Spins m}
    (h : multiplier c j k a) (i : Fin m) (hi : 1 ≤ frequency c (k i)) : a i = sc := by
  obtain ⟨b, _, hScalar, hLow, _⟩ := h
  have hRange : i ∈ Set.range b := by
    by_contra hOutside
    exact (not_lt_of_ge hi) (hLow i hOutside)
  obtain ⟨l, rfl⟩ := hRange
  exact hScalar l

private theorem selector_zero_of_support_incompatible (D : Labels x j) (v : x.H.E)
    {test : ∀ n, Shell n → Spins n → Prop} (hv : BodyPlacement.Supported x v test)
    (hDisjoint : ∀ n (k : Shell n) a, test n k a → ¬ multiplier c j k a) : D.U v = 0 := by
  apply (labelSectors x).zero_of_wave
  intro n
  filter_upwards [D.selects n v, hv n] with k hSelect hSupport
  funext a
  change x.F.wave n (D.U v) k a = 0
  rw [hSelect a]
  by_cases h : multiplier c j k a
  · rw [ite_eq_left h]
    by_contra hNonzero
    exact hDisjoint n k a (hSupport a hNonzero) h
  · rw [ite_eq_right h]

/-- A column supported on occupations below forty has zero labelled overlap. -/
theorem selector_zero_of_count_lt_forty (D : Labels x j) (v : x.H.E)
    (hv : BodyPlacement.Supported x v (fun n _ _ => n < 40)) : D.U v = 0 :=
  selector_zero_of_support_incompatible D v hv fun _ _ _ hn h =>
    (not_lt_of_ge (multiplier_count_ge_forty h)) hn

/-- A column requiring a non-scalar leg at frequency at least one has zero labelled overlap. -/
theorem selector_zero_of_nonscalar_high_frequency (D : Labels x j) (v : x.H.E)
    (hv : BodyPlacement.Supported x v (fun _ k a => ∃ i, 1 ≤ frequency c (k i) ∧ a i ≠ sc)) :
    D.U v = 0 := by
  apply selector_zero_of_support_incompatible D v hv
  rintro _ _ _ ⟨i, hi, hScalar⟩ h
  exact hScalar (multiplier_scalar_of_frequency_ge_one h i hi)

end QG.Scalar.Measurements.Laboratory
