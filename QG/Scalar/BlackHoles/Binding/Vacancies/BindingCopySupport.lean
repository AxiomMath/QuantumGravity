import QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly

/-! Zero components and uniform vacancy orthogonality for the canonical
source rows of the binding copies. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral
open QG.Canonical.BindingRanges (stripWindow rowSpan Vacancy)
open scoped InnerProductSpace

namespace QG.Scalar.Binding.BindingCopySupport

open GlobalTableSpectrum (floor)
open BindingChainAssembly (stripProjection)

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b} {j : ℕ}
  (G : FixedCompression.Inputs p x j)

/-- A fixed row below the assignment floor vanishes. -/
theorem fixedRow_beforeFloor {m : ℕ} (hm : m < floor j) : G.fixedRow m = 0 :=
  FixedRowProjections.fixedBeforeStart p x (floor j) G.moving m hm

/-- Every refined bin in a row below the assignment floor vanishes. -/
theorem bin_beforeFloor (a : BindingHeadBins.Index) (hm : a.1 < floor j) :
    BindingHeadBins.projection G a = 0 := by
  rw [BindingHeadBins.projection, fixedRow_beforeFloor G hm, mul_zero]

/-- Every assigned strip in a row below the assignment floor vanishes. -/
theorem strip_beforeFloor {m : ℕ} (hm : m < floor j) (i : ℕ) :
    stripProjection G m i = 0 := by
  rw [stripProjection, fixedRow_beforeFloor G hm, mul_zero]

/-- A measurable compressed-price cut disjoint from the row's bounded block
window vanishes on the entire fixed row. -/
theorem cut_eq_zero_of_disjoint {m : ℕ} {U : Set ℝ} (hU : MeasurableSet U)
    (h : Disjoint U (RowTableBlocks.window m)) :
    (FixedCompression.spectrum G).P U * G.fixedRow m = 0 := by
  let S := FixedCompression.spectrum G
  have hzero : S.P (∅ : Set ℝ) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact (lawZero S MeasurableSet.empty v).mp measure_empty
  calc
    S.P U * G.fixedRow m = S.P U * (S.P (RowTableBlocks.window m) * G.fixedRow m) := by
      rw [FixedCompression.blockSpectrum G m]
    _ = 0 := by
      rw [← mul_assoc, ← S.inter _ _ hU (RowTableBlocks.measurableSet_window m),
        disjoint_iff_inter_eq_empty.mp h, hzero, zero_mul]

/-- An assigned strip that misses the bounded block window has zero projection. -/
theorem strip_eq_zero_of_disjoint {m i : ℕ}
    (h : Disjoint (stripWindow i) (RowTableBlocks.window m)) :
    stripProjection G m i = 0 :=
  cut_eq_zero_of_disjoint G measurableSet_Ico h

/-- Every refined constituent of a strip that misses the bounded block
window has zero projection. -/
theorem bin_eq_zero_of_strip_disjoint (a : BindingHeadBins.Index)
    (h : Disjoint (stripWindow a.2.1) (RowTableBlocks.window a.1)) :
    BindingHeadBins.projection G a = 0 := by
  have hsub : BindingHeadBins.window a.2 ⊆ stripWindow a.2.1 := by
    rw [← BindingMesh.bin_cover a.2.1]
    exact subset_iUnion (BindingMesh.bin a.2.1) a.2.2
  exact cut_eq_zero_of_disjoint G measurableSet_Ico (h.mono_left hsub)

/-- Every measurable compressed-price cut of the fixed row still lies in
that fixed row. This includes the assigned strips and their refined bins. -/
theorem cut_range_subset_fixedRow {m : ℕ} {U : Set ℝ} (hU : MeasurableSet U) :
    Set.range ((FixedCompression.spectrum G).P U * G.fixedRow m) ⊆ Set.range (G.fixedRow m) := by
  rw [← (FixedCompression.blockSpectral G m hU).eq]
  rintro _ ⟨v, rfl⟩
  exact ⟨(FixedCompression.spectrum G).P U v, rfl⟩

private theorem fixedRow_inner_eq_zero {m : ℕ} (hm : floor j ≤ m) {w : x.H.E}
    (hrow : ∀ copy : Bool, ∀ v ∈ rowSpan x p m copy univ, ⟪v, w⟫_ℂ = 0) (v : x.H.E) :
    ⟪G.fixedRow m v, w⟫_ℂ = 0 := by
  let R := RowProjections.row x p (floor j) m
  have hcopy (copy : Bool) (u : x.H.E) : ⟪R copy u, w⟫_ℂ = 0 := by
    apply hrow copy
    rw [← RowProjections.rowRange x p (floor j) m hm copy]
    exact ⟨u, rfl⟩
  change ⟪R false v + (R true v - R true (G.moving v)), w⟫_ℂ = 0
  simp only [inner_add_left, inner_sub_left, hcopy, sub_zero, add_zero]

/-- The orthogonality floor can be chosen before the assignment. It applies
to both canonical copies at every price set and to the actual fixed rows of
every assignment, uniformly over all five/six-particle vacancy reads. -/
theorem exists_uniform_orthogonality_floor (p : Body.Calibration b) (x : Realized c) :
    ∃ M ≥ 1024,
      (∀ m ≥ M, ∀ (copy : Bool) (U : Set ℝ) {v : x.H.E},
        v ∈ rowSpan x p m copy U → ∀ {I : Set ℝ} (V : Vacancy x I) {w : x.H.E},
        V.reads w → ⟪v, w⟫_ℂ = 0) ∧
      (∀ {k : ℕ} (G : FixedCompression.Inputs p x k), ∀ m ≥ M, ∀ {v : x.H.E},
        v ∈ Set.range (G.fixedRow m) → ∀ {I : Set ℝ} (V : Vacancy x I) {w : x.H.E},
        V.reads w → ⟪v, w⟫_ℂ = 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (RowOccupations.eventually_rowSpan_orthogonal_vacancy p x)
  refine ⟨max 1024 N, le_max_left _ _, ?_, ?_⟩
  · intro m hm
    exact hN m ((le_max_right _ _).trans hm)
  · rintro k G m hm _ ⟨v, rfl⟩ I V w hw
    by_cases hfloor : floor k ≤ m
    · apply fixedRow_inner_eq_zero G hfloor _ v
      intro copy u hu
      exact hN m ((le_max_right _ _).trans hm) copy univ hu V hw
    · rw [fixedRow_beforeFloor G (lt_of_not_ge hfloor), zero_apply, inner_zero_left]

/-- For a given assignment, one common floor can also be taken at or above
its assignment floor. -/
theorem exists_orthogonality_floor :
    ∃ M ≥ floor j,
      (∀ m ≥ M, ∀ (copy : Bool) (U : Set ℝ) {v : x.H.E},
        v ∈ rowSpan x p m copy U → ∀ {I : Set ℝ} (V : Vacancy x I) {w : x.H.E},
        V.reads w → ⟪v, w⟫_ℂ = 0) ∧
      (∀ m ≥ M, ∀ {v : x.H.E},
        v ∈ Set.range (G.fixedRow m) → ∀ {I : Set ℝ} (V : Vacancy x I) {w : x.H.E},
        V.reads w → ⟪v, w⟫_ℂ = 0) := by
  obtain ⟨N, _, hrow, hfixed⟩ := exists_uniform_orthogonality_floor p x
  refine ⟨max (floor j) N, le_max_left _ _, ?_, ?_⟩
  · intro m hm
    exact hrow m ((le_max_right _ _).trans hm)
  · intro m hm
    exact hfixed G m ((le_max_right _ _).trans hm)

end QG.Scalar.Binding.BindingCopySupport
