import QG.Scalar.Integration.Placement.RegisteredVacancyColour
import QG.Scalar.Integration.LocalTests.RegisteredVisibleCarrier
import QG.Scalar.Integration.LocalTests.RegisteredVisibleCount
import QG.Scalar.Integration.LocalTests.RegisteredVisibleEvent
import QG.Scalar.Integration.LocalTests.RegisteredVisibleFamilies
import QG.Scalar.Integration.LocalTests.RegisteredVisibleSplit

/-! Field action of the total count and the left-slot events on visible families. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open private outerVisibleBand outerVisibleBand_measurable outerVisibleSquare
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The total count cut sends each generating join to a finite sum of joins
with projected visible and hidden factors. -/
theorem visible_number_fieldAction (c : Constants) {V : Set Space3}
    (hV : MeasurableSet V) (out : Bool) (n : ℕ) :
    FieldAction out (visibleFamilies c hV) (visibleFamilies c hV) ((base c).F.number.P (Iic (n : ℝ))) := by
  unfold visibleFamilies
  apply FieldAction.span
  rintro _ ⟨v, w, hv, hw, hb, rfl⟩
  change (fun t => (base c).F.number.P (Iic (n : ℝ)) (join hV (inRegion_free hv t) (hw t))) ∈
    fieldClose out (visibleFamilies c hV)
  apply fieldClose_base
  let slice (k : Fin (n + 1)) (t : ℝ) : completedHilbert.E :=
    join hV (inRegion_project (inRegion_free hv t) ShellObservable.number
      (measurableSet_singleton (k.val : ℝ)))
      (inRegion_project (hw t) ShellObservable.number (S := Iic ((n - k.val : ℕ) : ℝ)) measurableSet_Iic)
  have hSum : (fun t => (base c).F.number.P (Iic (n : ℝ)) (join hV (inRegion_free hv t) (hw t))) =
      ∑ k, slice k := by
    funext t
    rw [Finset.sum_apply]
    exact join_count hV (inRegion_free hv t) (hw t) n
  rw [hSum]
  exact (visibleFamilies c hV).sum_mem (fun k _ =>
    visible_slice_mem hV hv hw hb ShellObservable.number ShellObservable.number
      (measurableSet_singleton (k.val : ℝ)) (measurableSet_Iic (a := ((n - k.val : ℕ) : ℝ))))

/-- A spectral event of an observable determined by the left slots preserves
the visible family. Its left projection commutes with the free phase. -/
theorem visible_left_projection_fieldAction (c : Constants) {V : Set Space3}
    (hV : MeasurableSet V) (out : Bool) (C : ShellObservable ℝ) {U : Set ℝ} (hU : MeasurableSet U)
    (h : ∀ {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n) (k : Shell n),
      (∀ j, k (e (Sum.inl j)) ∈ Vᶜ) → (∀ j, k (e (Sum.inr j)) ∈ V) →
      C.value n k = C.value a (k ∘ e ∘ Sum.inl)) :
    FieldAction out (visibleFamilies c hV) (visibleFamilies c hV) ((C.spectral completedSectors).P U) := by
  unfold visibleFamilies
  apply FieldAction.span
  rintro _ ⟨v, w, hv, hw, hb, rfl⟩
  change (fun t => (C.spectral completedSectors).P U (join hV (inRegion_free hv t) (hw t))) ∈
    fieldClose out (visibleFamilies c hV)
  apply fieldClose_base
  have hEq : (fun t => (C.spectral completedSectors).P U (join hV (inRegion_free hv t) (hw t))) =
      fun t => join hV (inRegion_free (inRegion_project hv C hU) t) (hw t) := by
    funext t
    rw [join_project_left hV (inRegion_free hv t) (hw t) C hU h]
    congr 1
    exact visible_project_free c C hU v t
  rw [hEq]
  exact visible_mem hV (inRegion_project hv C hU) hw hb

/-- At the outer cut the lower square and band count tests only read the
visible factor. -/
theorem visible_carrier_lower_fieldActions (c : Constants) (i : ℕ) (stage : ℕ → ℕ) (out : Bool) :
    let P := visibleFamilies c (outerHiddenBand_measurable c i)
    FieldAction out P P
      (((outerVisibleSquare c i).spectral completedSectors).P (Ici ((1 + (stage i : ℝ))⁻¹))) ∧
      FieldAction out P P (((relativeEntry_countBandNumber (outerVisibleBand c i)
        (outerVisibleBand_measurable c i)).spectral completedSectors).P (Ici 5)) := by
  intro P
  refine ⟨visible_left_projection_fieldAction c (outerHiddenBand_measurable c i) out
      (outerVisibleSquare c i) measurableSet_Ici ?_,
    visible_left_projection_fieldAction c (outerHiddenBand_measurable c i) out
      (relativeEntry_countBandNumber (outerVisibleBand c i) (outerVisibleBand_measurable c i))
      measurableSet_Ici ?_⟩
  · intro a b n e k _ hRight
    exact outerVisibleSquare_split e k c hRight
  · intro a b n e k _ hRight
    exact outerVisibleCount_split e k c hRight

/-- On the visible family at the outer cut, the total and later visible energy
events suffice for the field action of the full carrier. -/
theorem visible_carrier_fieldAction (c : Constants) (visible i : ℕ) (stage : ℕ → ℕ)
    (hi : visible ≤ i) (out : Bool) :
    let P := visibleFamilies c (outerHiddenBand_measurable c i)
    FieldAction out P P
      (((rareReturn_outerVisibleObservable c 0).spectral completedSectors).P (Iic (10 ^ 5 * r i))) →
    (∀ l, i ≤ l → l ≤ i + 17 → FieldAction out P P
      (((rareReturn_outerVisibleObservable c (r l ^ 4)⁻¹).spectral completedSectors).P (Iio (r l)))) →
    FieldAction out P P (outerVisibleCarrierProjection completedSectors c visible i stage) := by
  intro P hTotal hBelow
  obtain ⟨hSquare, hCount⟩ := visible_carrier_lower_fieldActions c i stage out
  exact visibleCarrier_action c visible i stage hi out P hTotal hSquare hCount hBelow

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
