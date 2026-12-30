import QG.Canonical.BlackHoles.BindingRanges
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Orthogonal projections onto the actual canonical row spans and their
per-copy closed sums. The decomposition applies to every field vector. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges (scale rowSpan)

namespace QG.Scalar.Binding.RowProjections

private theorem hasSum_projections {H : Hilbert} {ι : Type}
    (S : ι → Submodule ℂ H.E) [∀ i, CompleteSpace (S i)]
    (hS : Pairwise (fun i j => S i ⟂ S j)) (v : H.E) :
    HasSum (fun i => (S i).starProjection v) ((iSup S).topologicalClosure.starProjection v) := by
  let T := (iSup S).topologicalClosure
  have hV : OrthogonalFamily ℂ (fun i => S i) (fun i => (S i).subtypeₗᵢ) :=
    OrthogonalFamily.of_pairwise hS
  have hrange : LinearMap.range hV.linearIsometry.toLinearMap = T := by
    simpa only [T, Submodule.subtypeₗᵢ_toLinearMap, Submodule.range_subtype] using hV.range_linearIsometry
  have hmem : T.starProjection v ∈ LinearMap.range hV.linearIsometry.toLinearMap := by
    rw [hrange]
    exact T.starProjection_apply_mem v
  obtain ⟨f, hf⟩ := hmem
  have hsum : HasSum (fun i => (f i : H.E)) (T.starProjection v) := by
    have hs := hV.hasSum_linearIsometry f
    change HasSum (fun i => (f i : H.E)) (hV.linearIsometry.toLinearMap f) at hs
    rwa [hf] at hs
  refine hsum.congr_fun fun i => ?_
  have hle : S i ≤ T := (le_iSup S i).trans (Submodule.le_topologicalClosure _)
  have hcomp : (S i).starProjection (T.starProjection v) = (S i).starProjection v :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hle) v
  have hsum_i := hsum.mapL (S i).starProjection
  change HasSum (fun j => (S i).starProjection (f j)) ((S i).starProjection (T.starProjection v)) at hsum_i
  rw [hcomp] at hsum_i
  symm
  apply HasSum.unique _ hsum_i
  rw [← Submodule.starProjection_eq_self_iff.mpr (f i).property]
  apply hasSum_single i
  intro j hj
  exact (Submodule.starProjection_apply_eq_zero_iff _).mpr ((hS hj).le (f j).property)

section Rows

variable {c : Constants} (x : Realized c) {radius : Radius} (p : Body.Calibration radius)
  (first : ℕ)

private def generators (m : ℕ) (copy : Bool) : Set x.H.E :=
  {v | ∃ (n : ℕ) (g : Space3 → Sector n) (hard : Bool),
    (∀ j, j ≠ n + 3 → x.F.wave j v =ᵐ[volume] 0) ∧
      x.F.wave (n + 3) v =ᵐ[volume] Body.sectionWave p x (scale m) copy hard Set.univ g}

private def rowSpace (m : ℕ) (copy : Bool) : Submodule ℂ x.H.E :=
  if first ≤ m then (Submodule.span ℂ (generators x p m copy)).topologicalClosure else ⊥

private instance rowSpace_complete (m : ℕ) (copy : Bool) : CompleteSpace (rowSpace x p first m copy) := by
  by_cases hm : first ≤ m
  · rw [rowSpace, ite_eq_left hm]
    infer_instance
  · rw [rowSpace, ite_eq_right hm]
    infer_instance

private theorem rowSpace_coe (m : ℕ) (copy : Bool) (hm : first ≤ m) :
    (rowSpace x p first m copy : Set x.H.E) = rowSpan x p m copy Set.univ := by
  rw [rowSpace, ite_eq_left hm, Submodule.topologicalClosure_coe]
  rfl

private def aggregateSpace (copy : Bool) : Submodule ℂ x.H.E :=
  (⨆ m, rowSpace x p first m copy).topologicalClosure

private instance aggregateSpace_complete (copy : Bool) :
    CompleteSpace (aggregateSpace x p first copy) := by
  unfold aggregateSpace
  infer_instance

private theorem aggregateSpace_coe (copy : Bool) :
    (aggregateSpace x p first copy : Set x.H.E) = Body.spanAt p x first copy Set.univ := by
  let G := Submodule.span ℂ {v | ∃ m ≥ first, v ∈ generators x p m copy}
  have hspace : aggregateSpace x p first copy = G.topologicalClosure := by
    apply le_antisymm
    · apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
      refine iSup_le fun m => ?_
      by_cases hm : first ≤ m
      · rw [rowSpace, ite_eq_left hm]
        apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
        exact Submodule.span_le.mpr fun w hw =>
          Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨m, hm, hw⟩)
      · rw [rowSpace, ite_eq_right hm]
        exact bot_le
    · apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
      apply Submodule.span_le.mpr
      rintro w ⟨m, hm, hw⟩
      have hrow : w ∈ rowSpace x p first m copy := by
        rw [rowSpace, ite_eq_left hm]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span hw)
      exact ((le_iSup (fun m => rowSpace x p first m copy) m).trans
        (Submodule.le_topologicalClosure _)) hrow
  rw [hspace, Submodule.topologicalClosure_coe]
  rfl

/-- The supplied orthogonality is on the actual closed row spans above the floor. -/
def PairwiseRows : Prop :=
  ∀ ⦃i j : ℕ × Bool⦄, i ≠ j → first ≤ i.1 → first ≤ j.1 →
    ∀ u ∈ rowSpan x p i.1 i.2 Set.univ, ∀ v ∈ rowSpan x p j.1 j.2 Set.univ, ⟪u, v⟫_ℂ = 0

private theorem rowSpace_orthogonal (apart : PairwiseRows x p first) {i j : ℕ × Bool} (hij : i ≠ j) :
    rowSpace x p first i.1 i.2 ⟂ rowSpace x p first j.1 j.2 := by
  by_cases hi : first ≤ i.1
  · by_cases hj : first ≤ j.1
    · apply Submodule.isOrtho_iff_inner_eq.mpr
      intro u hu v hv
      change u ∈ (rowSpace x p first i.1 i.2 : Set x.H.E) at hu
      change v ∈ (rowSpace x p first j.1 j.2 : Set x.H.E) at hv
      rw [rowSpace_coe x p first i.1 i.2 hi] at hu
      rw [rowSpace_coe x p first j.1 j.2 hj] at hv
      exact apart hij hi hj u hu v hv
    · simp only [rowSpace, ite_eq_right hj, Submodule.isOrtho_bot_right]
  · simp only [rowSpace, ite_eq_right hi, Submodule.isOrtho_bot_left]

/-- The orthogonal projection onto this scale and copy, with zero below the floor. -/
def row (m : ℕ) (copy : Bool) : Op x.H :=
  (rowSpace x p first m copy).starProjection

/-- The orthogonal projection onto the closed sum of one copy's rows. -/
def aggregate (copy : Bool) : Op x.H :=
  (aggregateSpace x p first copy).starProjection

theorem rowProjection (m : ℕ) (copy : Bool) : Body.project (row x p first m copy) :=
  ⟨isSelfAdjoint_starProjection (rowSpace x p first m copy),
    Submodule.isIdempotentElem_starProjection (rowSpace x p first m copy)⟩

theorem aggregateProjection (copy : Bool) : Body.project (aggregate x p first copy) :=
  ⟨isSelfAdjoint_starProjection (aggregateSpace x p first copy),
    Submodule.isIdempotentElem_starProjection (aggregateSpace x p first copy)⟩

theorem rowRange (m : ℕ) (hm : first ≤ m) (copy : Bool) :
    Set.range (row x p first m copy) = rowSpan x p m copy Set.univ := by
  change ((rowSpace x p first m copy).starProjection.range : Set x.H.E) = _
  rw [Submodule.range_starProjection, rowSpace_coe x p first m copy hm]

theorem aggregateRange (copy : Bool) :
    Set.range (aggregate x p first copy) = Body.spanAt p x first copy Set.univ := by
  change ((aggregateSpace x p first copy).starProjection.range : Set x.H.E) = _
  rw [Submodule.range_starProjection, aggregateSpace_coe]

theorem rowBeforeStart (m : ℕ) (hm : m < first) (copy : Bool) : row x p first m copy = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : row x p first m copy v ∈ rowSpace x p first m copy :=
    (rowSpace x p first m copy).starProjection_apply_mem v
  rw [rowSpace, ite_eq_right (not_le_of_gt hm)] at hv
  simpa only [Submodule.mem_bot, zero_apply] using hv

theorem rowApart (apart : PairwiseRows x p first) :
    Pairwise (fun i j : ℕ × Bool => row x p first i.1 i.2 * row x p first j.1 j.2 = 0) := by
  intro i j hij
  exact (rowSpace_orthogonal x p first apart hij).starProjection_comp_starProjection

/-- The row projections sum in Hilbert norm to the orthogonal projection
onto the closed copy span, on every input vector. -/
theorem rowSum (apart : PairwiseRows x p first) (copy : Bool) (v : x.H.E) :
    HasSum (fun m => row x p first m copy v) (aggregate x p first copy v) :=
  hasSum_projections (fun m => rowSpace x p first m copy)
    (fun m k hij => rowSpace_orthogonal x p first apart
      (i := (m, copy)) (j := (k, copy)) (fun h => hij (congrArg Prod.fst h))) v

theorem aggregateApart (apart : PairwiseRows x p first) :
    Pairwise (fun b₁ b₂ => aggregate x p first b₁ * aggregate x p first b₂ = 0) := by
  intro b₁ b₂ hb
  have hsup : (⨆ m, rowSpace x p first m b₁) ⟂ (⨆ m, rowSpace x p first m b₂) :=
    Submodule.isOrtho_iSup_left.mpr fun m => Submodule.isOrtho_iSup_right.mpr fun k =>
      rowSpace_orthogonal x p first apart (i := (m, b₁)) (j := (k, b₂))
        (fun h => hb (congrArg Prod.snd h))
  have hclosure : aggregateSpace x p first b₁ ⟂ aggregateSpace x p first b₂ := by
    unfold aggregateSpace
    rw [Submodule.isOrtho_iff_le, Submodule.orthogonal_closure]
    exact Submodule.topologicalClosure_minimal _ hsup.le (Submodule.isClosed_orthogonal _)
  exact hclosure.starProjection_comp_starProjection

end Rows

end QG.Scalar.Binding.RowProjections
