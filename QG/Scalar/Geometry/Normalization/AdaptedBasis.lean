import QG.Boson.RealFrame
import QG.Approximation.Symbols.Batches

/-! Real Hilbert bases adapted to increasing finite-dimensional spaces.
Batch endpoints survive normalization even when entire batches are redundant. -/

noncomputable section
open Set Submodule InnerProductSpace
open scoped InnerProductSpace
namespace QG.Scalar.Geometry
open Boson Approximation.Batches

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem concatenate (V : ℕ → Submodule ℝ E) (hm : Monotone V)
    (hf : ∀ n, FiniteDimensional ℝ (V n)) :
    ∃ f : ℕ → E, ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ n, span ℝ (f '' Iio (N n)) = V n := by
  classical
  have hfin (n) : (V n).FG := Module.Finite.iff_fg.mp (hf n)
  choose s hs using hfin
  refine ⟨item s, fun n => start s (n+1), fun _ _ h => (strict s) (Nat.succ_lt_succ h), fun n => ?_⟩
  refine le_antisymm (span_le.mpr ?_) ?_
  · rintro _ ⟨i, hi, rfl⟩
    rcases item_spec s i with hi' | hi'
    · apply hm ((stage_le s).mpr hi)
      rw [← hs]
      exact subset_span hi'
    · rw [hi']
      exact zero_mem _
  · rw [← hs]
    exact span_mono (capture s n)

/-- Gram–Schmidt with removal of all null steps. The conclusion specifies
the output length corresponding to *each* input prefix. -/
private theorem prunePrefixes (a : ℕ → E) (ha : LinearIndependent ℝ a) (f : ℕ → E)
    (hf : Dense (span ℝ (range f) : Set E)) :
    ∃ b : HilbertBasis ℕ ℝ E, ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ k, ∃ n, k ≤ r n ∧ span ℝ (b '' Iio n) = span ℝ (f '' Iio k) := by
  classical
  let w := gramSchmidtNormed ℝ f
  let B := {i : ℕ | w i ≠ 0}
  have hall : span ℝ (w '' B) = span ℝ (range f) := by
    have he : span ℝ (range w) = span ℝ (range f) :=
      (span_gramSchmidtNormed_range f).trans (span_gramSchmidt ℝ f)
    rw [← he]
    refine le_antisymm (span_mono (image_subset_range _ _)) (span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    by_cases hj : w j = 0
    · rw [hj]; exact zero_mem _
    · exact subset_span ⟨j,hj,rfl⟩
  have hInf : Infinite B := by
    refine ⟨fun h => ?_⟩
    have hfin := (Set.toFinite B).image w
    let : Finite (w '' B) := hfin.to_subtype
    have : FiniteDimensional ℝ (span ℝ (w '' B)) := FiniteDimensional.span_of_finite _ hfin
    rw [← hall] at hf
    have hsub : range a ⊆ ↑(span ℝ (w '' B)) := fun x _ =>
      (span ℝ (w '' B)).closed_of_finiteDimensional.closure_subset (hf x)
    exact (Infinite.not_finite (α := ℕ)) (ha.finite_of_le_span_finite a _ hsub)
  let e := Nat.Subtype.orderIsoOfNat B
  let r := fun i => (e i).val
  have hr : StrictMono r := fun _ _ h => e.strictMono h
  have ho : Orthonormal ℝ (w ∘ r) :=
    (gramSchmidtNormed_orthonormal' (𝕜 := ℝ) f).comp e e.injective
  have htotal : ⊤ ≤ (span ℝ (range (w ∘ r))).topologicalClosure := by
    have he : range (w ∘ r) = w '' B := by
      change range ((w ∘ (Subtype.val : B → ℕ)) ∘ e) = _
      rw [e.surjective.range_comp, range_comp, Subtype.range_coe]
    rw [he, hall, dense_iff_topologicalClosure_eq_top.mp hf]
  refine ⟨HilbertBasis.mk ho htotal, r, hr, fun k => ?_⟩
  have h : ∃ i, k ≤ r i := ⟨k, hr.id_le k⟩
  let n := Nat.find h
  refine ⟨n, Nat.find_spec h, ?_⟩
  rw [← span_gramSchmidt_Iio ℝ f, ← span_gramSchmidtNormed, HilbertBasis.coe_mk]
  change span ℝ ((w ∘ r) '' Iio n) = span ℝ (w '' Iio k)
  refine le_antisymm (span_mono ?_) (span_le.mpr ?_)
  · rintro _ ⟨j,hj,rfl⟩
    exact ⟨r j, not_le.mp (Nat.find_min h hj), rfl⟩
  rintro _ ⟨j,hj,rfl⟩
  by_cases hz : w j = 0
  · rw [hz]; exact zero_mem _
  obtain ⟨i,hi⟩ := e.surjective ⟨j,hz⟩
  have hij : r i = j := congrArg Subtype.val hi
  exact subset_span ⟨i, hr.lt_iff_lt.mp ((hij.trans_lt hj).trans_le (Nat.find_spec h)),
    congrArg w hij⟩

theorem adaptedBasis (a : ℕ → E) (ha : LinearIndependent ℝ a)
    (V : ℕ → Submodule ℝ E) (hm : Monotone V)
    (hf : ∀ n, FiniteDimensional ℝ (V n))
    (ht : ∀ v, (∀ n, ∀ u ∈ V n, ⟪u,v⟫_ℝ = 0) → v = 0) :
    ∃ b : HilbertBasis ℕ ℝ E, ∃ count : ℕ → ℕ, StrictMono count ∧
      ∀ m, ∃ n, span ℝ (b '' Iio (count m)) = V n := by
  obtain ⟨f, N, hN, hV⟩ := concatenate V hm hf
  have hd : Dense (span ℝ (range f) : Set E) := by
    rw [dense_iff_topologicalClosure_eq_top, topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    refine ht v fun n u hu => (Submodule.mem_orthogonal _ _).mp hv u ?_
    rw [← hV] at hu
    exact span_mono (image_subset_range _ _) hu
  obtain ⟨b, r, hr, hp⟩ :=
    prunePrefixes a ha f hd
  refine ⟨b, Nat.exists_strictMono_subsequence (P := fun j => ∃ n, span ℝ (b '' Iio j) = V n) ?_⟩
  intro j
  obtain ⟨i, hi, he⟩ := hp (N (r j + 1))
  exact ⟨i, hr.lt_iff_lt.mp ((Nat.lt_succ_self _).trans_le ((hN.id_le _).trans hi)),
    r j + 1, he.trans (hV _)⟩

end QG.Scalar.Geometry
