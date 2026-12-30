import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame

/-! Extraction of the threshold-selected hard shell and its shape. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredShift

open QG.ScalarModel QG.ScalarModel.BH
open Canonical.BindingRanges (shape)
open QG.Scalar.Binding (vacancyShape_measurable)
open private vacancyFrameShape_isometry_perm from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame

set_option autoImplicit false

/-- Select and order exactly the legs above the threshold, testing
their energy and the shape of the selected shell. -/
def extract (c : Constants) (T : ℝ) {m : ℕ} (S : Set (Shell m)) {n : ℕ}
    (k : Shell n) : Prop :=
  ∃ e : Fin m ↪ Fin n, (∀ i, T < frequency c (k i) ↔ ∃ j, e j = i) ∧
    10 * T < Body.energy c (k ∘ e) ∧ shape (k ∘ e) ∈ S

/-- The extraction event is measurable separately on each sector. -/
theorem extract_measurable (c : Constants) (T : ℝ) {m n : ℕ} {S : Set (Shell m)}
    (hS : MeasurableSet S) : Measurable (extract c T S (n := n)) := by
  have hFreq (i : Fin n) : Measurable (fun k : Shell n => frequency c (k i)) := by
    unfold frequency
    exact measurable_const.mul (measurable_pi_apply i).norm
  let accepted (e : Fin m ↪ Fin n) : Set (Shell n) :=
    {k | (∀ i, T < frequency c (k i) ↔ ∃ j, e j = i) ∧
      10 * T < Body.energy c (k ∘ e) ∧ shape (k ∘ e) ∈ S}
  have hAccepted (e : Fin m ↪ Fin n) : MeasurableSet (accepted e) := by
    have hLeg (i : Fin n) : MeasurableSet
        {k : Shell n | T < frequency c (k i) ↔ ∃ j, e j = i} := by
      by_cases h : ∃ j, e j = i
      · simpa only [h, iff_true] using measurableSet_lt measurable_const (hFreq i)
      · simpa only [h, iff_false, not_lt] using measurableSet_le (hFreq i) measurable_const
    have hEnergy : Measurable (fun k : Shell n => Body.energy c (k ∘ e)) :=
      Finset.measurable_sum _ (fun i _ => hFreq (e i))
    have hEmbed : Measurable (fun k : Shell n => k ∘ e : Shell n → Shell m) :=
      Measurable.of_eval fun i => measurable_pi_apply (e i)
    have hEnergyCut : MeasurableSet {k : Shell n | 10 * T < Body.energy c (k ∘ e)} :=
      measurableSet_lt measurable_const hEnergy
    have hShape := hS.preimage ((vacancyShape_measurable m).comp hEmbed)
    convert (MeasurableSet.iInter hLeg).inter (hEnergyCut.inter hShape) using 1
    ext k
    simp only [accepted, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, Function.comp_apply]
  have hUnion : {k : Shell n | extract c T S k} = ⋃ e : Fin m ↪ Fin n, accepted e := by
    ext k
    simp only [extract, accepted, mem_ofPred_eq, mem_iUnion]
  have hEvent : MeasurableSet {k : Shell n | extract c T S k} := by
    rw [hUnion]
    exact MeasurableSet.iUnion hAccepted
  exact hEvent.mem

/-- Restricting to an embedding that retains every hard leg preserves
the extracted shell, with its selected order. -/
theorem extract_comp_iff (c : Constants) (T : ℝ) {m l n : ℕ} (S : Set (Shell m))
    (f : Fin l ↪ Fin n) (k : Shell n)
    (hCover : ∀ i, T < frequency c (k i) → ∃ j, f j = i) :
    extract c T S k ↔ extract c T S (k ∘ f) := by
  constructor
  · rintro ⟨e, hExact, hEnergy, hShape⟩
    have hImage (j : Fin m) : ∃ i : Fin l, f i = e j :=
      hCover (e j) ((hExact (e j)).2 ⟨j, rfl⟩)
    choose lift hLift using hImage
    let d : Fin m ↪ Fin l := ⟨lift, fun i j hij =>
      e.injective ((hLift i).symm.trans ((congrArg f hij).trans (hLift j)))⟩
    have hShell : (k ∘ f) ∘ d = k ∘ e := funext fun i => congrArg k (hLift i)
    refine ⟨d, ?_, hShell.symm ▸ hEnergy, hShell.symm ▸ hShape⟩
    intro i
    change T < frequency c (k (f i)) ↔ ∃ j, lift j = i
    rw [hExact (f i)]
    exact ⟨fun ⟨j, hj⟩ => ⟨j, f.injective ((hLift j).trans hj)⟩,
      fun ⟨j, hj⟩ => ⟨j, (hLift j).symm.trans (congrArg f hj)⟩⟩
  · rintro ⟨d, hExact, hEnergy, hShape⟩
    refine ⟨d.trans f, ?_, hEnergy, hShape⟩
    intro i
    constructor
    · intro hi
      obtain ⟨j, rfl⟩ := hCover i hi
      obtain ⟨a, ha⟩ := (hExact j).1 hi
      exact ⟨a, congrArg f ha⟩
    · rintro ⟨j, rfl⟩
      exact (hExact (d j)).2 ⟨j, rfl⟩

/-- A common isometry preserves the extraction event when the shape
test is invariant under that isometry. -/
theorem extract_isometry_iff (c : Constants) (T : ℝ) {m n : ℕ} (S : Set (Shell m))
    (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (h : ∀ y : Shell m, (fun i => R (y i)) ∈ S ↔ y ∈ S) (k : Shell n) :
    extract c T S (fun i => R (k i)) ↔ extract c T S k := by
  have hFreq (p : Space3) : frequency c (R p) = frequency c p := by
    simp only [frequency, R.norm_map]
  have hEnergy (y : Shell m) : Body.energy c (fun i => R (y i)) = Body.energy c y := by
    simp only [Body.energy, hFreq]
  have hShape (y : Shell m) : shape (fun i => R (y i)) ∈ S ↔ shape y ∈ S := by
    have hEquiv : shape (fun i => R (y i)) = fun i => R (shape y i) :=
      vacancyFrameShape_isometry_perm R (Equiv.refl _) y
    rw [hEquiv, h (shape y)]
  unfold extract
  apply exists_congr
  intro e
  change ((∀ i, T < frequency c (R (k i)) ↔ ∃ j, e j = i) ∧
    10 * T < Body.energy c (fun i => R ((k ∘ e) i)) ∧
    shape (fun i => R ((k ∘ e) i)) ∈ S) ↔ _
  simp only [hFreq, hEnergy, hShape]

end QG.Scalar.Integration.RegisteredShift
