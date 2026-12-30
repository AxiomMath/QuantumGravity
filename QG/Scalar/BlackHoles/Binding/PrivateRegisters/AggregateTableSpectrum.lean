import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableSpectrum

/-! The spectral cuts of a shell observable that agrees with all canonical
rows act on the closed aggregate copy span with the prescribed ranges. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical BigOperators Topology
open QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges (scale rowSpan)
open QG.Scalar.Binding.RowProjections (row aggregate PairwiseRows rowSum rowApart rowProjection
  aggregateProjection rowBeforeStart)
open QG.Scalar.Binding.RowTableSpectrum (sectors CutsRow cut_commutes_row_of_cut
  cut_rowRange_of_cut rowSubmodule rowSubmodule_coe)

namespace QG.Scalar.Binding.AggregateTableSpectrum

variable {c : Constants} {radius : Radius} (p : Body.Calibration radius) (x : Realized c)

private def generators (first : ℕ) (copy : Bool) (U : Set ℝ) : Set x.H.E :=
  {v | ∃ m ≥ first, ∃ (n : ℕ) (g : Space3 → Sector n) (hard : Bool),
    (∀ j, j ≠ n + 3 → x.F.wave j v =ᵐ[volume] 0) ∧
      x.F.wave (n + 3) v =ᵐ[volume] Body.sectionWave p x (scale m) copy hard U g}

private def spanModule (first : ℕ) (copy : Bool) (U : Set ℝ) : Submodule ℂ x.H.E :=
  (Submodule.span ℂ (generators p x first copy U)).topologicalClosure

private theorem spanModule_coe (first : ℕ) (copy : Bool) (U : Set ℝ) :
    (spanModule p x first copy U : Set x.H.E) = Body.spanAt p x first copy U := by
  rw [spanModule, Submodule.topologicalClosure_coe]
  rfl

private theorem row_le_span {first m : ℕ} (hm : first ≤ m) (copy : Bool) (U : Set ℝ) :
    rowSubmodule p x m copy U ≤ spanModule p x first copy U := by
  unfold rowSubmodule
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨n, g, hard, hzero, hwave⟩
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨m, hm, n, g, hard, hzero, hwave⟩)

private theorem aggregate_fixes_row {first : ℕ} (apart : PairwiseRows x p first) (copy : Bool)
    (m : ℕ) (v : x.H.E) : aggregate x p first copy (row x p first m copy v) = row x p first m copy v := by
  have hs : HasSum (fun k => row x p first k copy (row x p first m copy v))
      (row x p first m copy (row x p first m copy v)) := by
    apply hasSum_single m
    intro k hk
    have hkm : (k, copy) ≠ (m, copy) := fun e => hk (congrArg Prod.fst e)
    exact congrArg (fun T : Op x.H => T v) (rowApart x p first apart hkm)
  exact ((rowSum x p first apart copy _).unique hs).trans
    (congrArg (fun T : Op x.H => T v) (rowProjection x p first m copy).2)

variable (A : QG.Boson.ShellObservable ℝ) {first : ℕ} (apart : PairwiseRows x p first) (copy : Bool)
  (hcut : ∀ m ≥ first, CutsRow p x A m copy)

include apart hcut

/-- Continuity of the cut transports commutation through the Hilbert sum. -/
theorem cut_commutes_aggregate {U : Set ℝ} (hU : MeasurableSet U) :
    Commute (aggregate x p first copy) ((A.spectral (sectors x)).P U) := by
  let T := (A.spectral (sectors x)).P U
  show aggregate x p first copy * T = T * aggregate x p first copy
  apply ContinuousLinearMap.ext
  intro v
  have hs := (rowSum x p first apart copy v).mapL T
  apply (rowSum x p first apart copy (T v)).unique
  refine hs.congr_fun fun m => ?_
  change row x p first m copy (T v) = T (row x p first m copy v)
  by_cases hm : first ≤ m
  · exact congrArg (fun P : Op x.H => P v) (cut_commutes_row_of_cut p x (hcut m hm) hm hU).eq
  · rw [rowBeforeStart x p first m (Nat.lt_of_not_ge hm), zero_apply, zero_apply, map_zero]

/-- The measurable global cut of this copy has exactly the closed span of
its canonically filtered sections, across all scales above the floor. -/
theorem cut_aggregateRange {U : Set ℝ} (hU : MeasurableSet U) :
    Set.range ((A.spectral (sectors x)).P U * aggregate x p first copy) =
      Body.spanAt p x first copy U := by
  let T := (A.spectral (sectors x)).P U
  let P := aggregate x p first copy
  let S := spanModule p x first copy U
  have hT : IsIdempotentElem T := by
    change T * T = T
    simpa only [Set.inter_self] using ((A.spectral (sectors x)).inter U U hU hU).symm
  have hTP : IsIdempotentElem (T * P) :=
    IsIdempotentElem.mul_of_commute (cut_commutes_aggregate p x A apart copy hcut hU).symm
      hT (aggregateProjection x p first copy).2
  have hrow (m : ℕ) (hm : first ≤ m) :
      Set.range (T * row x p first m copy) = rowSpan x p m copy U :=
    cut_rowRange_of_cut p x (hcut m hm) hm hU
  change Set.range (T * P) = Body.spanAt p x first copy U
  rw [← spanModule_coe p x first copy U]
  apply Set.Subset.antisymm
  · rintro _ ⟨v, rfl⟩
    have hs := (rowSum x p first apart copy v).mapL T
    change Tendsto (fun s : Finset ℕ => ∑ m ∈ s, T (row x p first m copy v)) atTop (𝓝 (T (P v))) at hs
    have hclosed : IsClosed (S : Set x.H.E) := Submodule.isClosed_topologicalClosure _
    apply hclosed.mem_of_tendsto hs
    refine Eventually.of_forall fun s => S.sum_mem fun m _ => ?_
    by_cases hm : first ≤ m
    · apply row_le_span p x hm copy U
      change T (row x p first m copy v) ∈ (rowSubmodule p x m copy U : Set x.H.E)
      rw [rowSubmodule_coe, ← hrow m hm]
      exact ⟨v, rfl⟩
    · rw [rowBeforeStart x p first m (Nat.lt_of_not_ge hm), zero_apply, map_zero]
      exact S.zero_mem
  · show S ≤ (T * P).range
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (ContinuousLinearMap.IsIdempotentElem.isClosed_range hTP)
    rintro v ⟨m, hm, n, g, hard, hzero, hwave⟩
    have hv : v ∈ rowSpan x p m copy U :=
      subset_closure (Submodule.subset_span ⟨n, g, hard, hzero, hwave⟩)
    rw [← hrow m hm] at hv
    obtain ⟨w, rfl⟩ := hv
    refine ⟨row x p first m copy w, ?_⟩
    change T (P (row x p first m copy w)) = T (row x p first m copy w)
    rw [aggregate_fixes_row p x apart copy m w]

end QG.Scalar.Binding.AggregateTableSpectrum
