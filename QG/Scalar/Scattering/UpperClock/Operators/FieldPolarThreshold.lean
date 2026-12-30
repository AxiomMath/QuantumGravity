import QG.Scalar.Scattering.UpperClock.TrialRows.FieldCoarseDecision
import QG.Scalar.Scattering.UpperClock.Operators.FieldInducedPolar
import Mathlib.Analysis.Real.Cardinality

/-! A common polar cutoff preserving the field closure at both time ends. -/

noncomputable section

open Set MeasureTheory TopologicalSpace QG.ScalarModel QG.Recognition QG.Spectral

namespace QG.Scalar.Scattering

open QG.Canonical
open QG.Canonical.UpperClock (goodOverlap fittedPartial)
open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum)
open private overlap_selfAdjoint from QG.Scalar.Scattering.UpperClock.Operators.UpperFitPolar
open private times_neBot from QG.Scalar.Scattering.Radial.RadialTranslateComposition

set_option autoImplicit false

/-- A separable spectral realization has at most countably many nonzero
singleton projections. Its finite scalar laws on a dense sequence detect them all. -/
private theorem singletonProjections_countable {H : Hilbert} (S : Spectrum H) :
    {a : ℝ | S.P {a} ≠ 0}.Countable := by
  have hMass (n : ℕ) : {a : ℝ | S.law (denseSeq H.E n) {a} ≠ 0}.Countable := by
    let μ := S.law (denseSeq H.E n)
    let : IsFiniteMeasure μ := S.finite _
    have hSum : (∑' a : ℝ, μ {a}) ≤ μ univ :=
      tsum_measure_le_measure_univ (fun a => (measurableSet_singleton a).nullMeasurableSet)
        (fun _ _ hab => (disjoint_singleton.mpr hab).aedisjoint)
    exact Summable.countable_support_ennreal (ne_top_of_le_ne_top (measure_ne_top μ _) hSum)
  refine (Set.countable_iUnion hMass).mono fun a ha => ?_
  by_contra h
  apply ha
  apply ContinuousLinearMap.ext
  intro v
  rw [zero_apply]
  refine (denseRange_denseSeq H.E).induction_on v
    (isClosed_eq (S.P {a}).continuous continuous_const) fun n => ?_
  apply (lawZero S (measurableSet_singleton a) _).mp
  by_contra hn
  exact h (mem_iUnion.mpr ⟨n, hn⟩)

variable {c : Constants}

/-- One cutoff strictly between one third and two thirds works for every
pair of projections in a countable family and for both signed field closures. -/
theorem exists_fieldPolarThreshold {ι : Type*} [Countable ι]
    (x : Realized c) (T U : ι → Op x.H)
    (hT : ∀ i, CellFrame.IsProjection (T i))
    (hU : ∀ i, CellFrame.IsProjection (U i))
    (hAT : ∀ i out, FieldAction out (fieldFamilies x) (fieldFamilies x) (T i))
    (hAU : ∀ i out, FieldAction out (fieldFamilies x) (fieldFamilies x) (U i)) :
    ∃ a ∈ Ioo (1/3 : ℝ) (2/3), ∀ i out,
      FieldAction out (fieldFamilies x) (fieldFamilies x)
        (goodOverlap (T i) (U i) (hT i) (hU i) a) ∧
      FieldAction out (fieldFamilies x) (fieldFamilies x)
        (fittedPartial (T i) (U i) (hT i) (hU i) a) := by
  classical
  obtain ⟨R⟩ := exists_fieldRealization x
  choose Y hYint using fun i out => (R.fieldAction_iff_intertwines out (T i)).mp (hAT i out)
  choose W hWint using fun i out => (R.fieldAction_iff_intertwines out (U i)).mp (hAU i out)
  have hProjection (out : Bool) {A : Op x.H} {B : Op R.G}
      (hA : CellFrame.IsProjection A) (h : (R.signed out).Intertwines (R.signed out) A B) :
      CellFrame.IsProjection B := by
    let := times_neBot out
    have hB := h.projection ⟨hA.2, hA.1⟩
    exact ⟨hB.isSelfAdjoint, hB.isIdempotentElem.eq⟩
  have hY (i : ι) (out : Bool) := hProjection out (hT i) (hYint i out)
  have hW (i : ι) (out : Bool) := hProjection out (hU i) (hWint i out)
  have hSelf (i : ι) (out : Bool) :=
    overlap_selfAdjoint (Y i out) (W i out) (hY i out) (hW i out)
  let S (i : ι) (out : Bool) :=
    boundedSpectrum (Y i out * W i out * Y i out) (hSelf i out)
  let bad := ⋃ i, ⋃ out, {a : ℝ | (S i out).P {a} ≠ 0}
  have hc : bad.Countable := Set.countable_iUnion fun i =>
    Set.countable_iUnion fun out => singletonProjections_countable (S i out)
  have hn : ¬ Ioo (1/3 : ℝ) (2/3) ⊆ bad := fun hs => by
    have h := Cardinal.Real.Ioo_countable_iff.mp (hc.mono hs)
    norm_num at h
  obtain ⟨a, ha, hbad⟩ := not_subset.mp hn
  have ha' : a ∈ Ioo (0 : ℝ) 1 :=
    ⟨(by norm_num : (0 : ℝ) < 1/3).trans ha.1, ha.2.trans (by norm_num)⟩
  refine ⟨a, ha, fun i out => ?_⟩
  have hAtom : (S i out).P {a} = 0 := by
    by_contra h
    exact hbad (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨out, h⟩⟩)
  obtain ⟨hGood, hPolar⟩ :=
    (hYint i out).polar (hWint i out) (hT i) (hU i) (hY i out) (hW i out)
      ha' (hSelf i out) hAtom
  exact ⟨(R.fieldAction_iff_intertwines out _).mpr ⟨_, hGood⟩,
    (R.fieldAction_iff_intertwines out _).mpr ⟨_, hPolar⟩⟩

end QG.Scalar.Scattering
