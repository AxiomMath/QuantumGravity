import QG.Recognition.Criterion
import QG.Recognition.Stability

/-! Prescribed identifications. It suffices to align the word columns of any
one total list, even for isometries into the continuum. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar}
    {J : Identifications A C} {W : ∀ i, Unitary (A.H i) C.H}

def Aligned (A : Arrays hbar) (C : Continuum hbar) (J : Identifications A C) : Prop :=
  ∃ u : ℕ → Words, u 0 = [] ∧ Total (C.D.S.column ∘ u) ∧
    ∀ n, Tendsto (fun i => J i ((A.osc i).dyn.S.column (u n)))
      A.grid.tail (𝓝 (C.D.S.column (u n)))

theorem alignedOfLimit (h : IsLimit A C J) : Aligned A C J := by
  let := arraySeparable A
  obtain ⟨u, hu, he⟩ := denseWords C.D.S C.strong (waitContinuous C)
  refine ⟨u, hu, ?_, fun n => includedColumn h.products h.grounds (u n)⟩
  rw [totalSpan]
  apply Dense.of_closure
  apply ((totalSpan _).mp (continuumTotal C)).mono
  rw [← Submodule.topologicalClosure_coe]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun w =>
    closure_mono (Submodule.subset_span (R := ℂ)) (he w))

/-- Between two registrations, use the inverse of the onto one. -/
def compareIso (J : Identifications A C) (W : ∀ i, Unitary (A.H i) C.H)
    (i : A.grid.Index) : Iso C.H C.H := (J i).comp (W i).symm.toLinearIsometry

theorem compareAt (J : Identifications A C) (W : ∀ i, Unitary (A.H i) C.H)
    (i : A.grid.Index) (v : (A.H i).E) : compareIso J W i (W i v) = J i v :=
  congrArg (J i) ((W i).symm_apply_apply v)

theorem compareLimit (h : Aligned A C J) (hc : ColumnLimits A.net C.D.S W) (v : C.H.E) :
    Tendsto (fun i => compareIso J W i v) A.grid.tail (𝓝 v) := by
  obtain ⟨u, _, ht, hu⟩ := h
  refine contractionsOnTotal (H := C.H) ht (fun i => (compareIso J W i).toContinuousLinearMap)
    1 (fun i x => (LinearIsometry.norm_map _ x).le) (fun _ => le_rfl) ?_ v
  intro n
  apply (hu n).congr_dist
  let x := fun i => (A.osc i).dyn.S.column (u n)
  have hd (i : A.grid.Index) :
      dist (J i (x i)) (compareIso J W i (C.D.S.column (u n))) =
      dist (W i (x i)) (C.D.S.column (u n)) := by
    rw [← compareAt J W, (compareIso J W i).isometry.dist_eq]
  exact (tendsto_iff_dist_tendsto_zero.mp (columnAt hc (u n))).congr fun i => (hd i).symm

theorem limitOfAlignment (h : Aligned A C J) (hc : ColumnLimits A.net C.D.S W)
    (ht : CoherentTails A) : IsLimit A C J := by
  have he : postIso (compareIso J W) (asIso W) = J :=
    funext fun i => LinearIsometry.ext (compareAt J W i)
  rw [← he]
  exact stableLimit (compareLimit h hc) (limitOfColumns hc ht)

theorem specifiedIff : IsLimit A C J ↔ K1 A.net C.kernel ∧ CoherentTails A ∧ Aligned A C J := by
  refine ⟨fun h => ⟨necessaryK1 h, (necessaryK3 h).1, alignedOfLimit h⟩, ?_⟩
  rintro ⟨h, ht, ha⟩
  let := arraySeparable A
  have hi : ¬FiniteDimensional ℂ C.H.E := by
    apply infiniteOfPair C.D.S
    · rw [C.skew]; exact sigmaSkew
    · rw [C.skew]; exact sigmaScale
    · rw [C.skew]; exact physicalPair A
  obtain ⟨W, hc⟩ := registeredColumns (A := A.net) (H := C.H) C.D.S C.strong (waitContinuous C) h
    (fun i => oscillatorInfinite (A.osc i) (A.grid.g_pos i)) hi
  exact limitOfAlignment ha hc ht

end QG.Recognition
