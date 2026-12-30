import QG.Approximation.Symbols.Flat

/-! Volume I · Axes. Normalize once in each species. The same initial coordinates are used
for incomparable rectangles and for both slots. -/

noncomputable section
open Set Submodule InnerProductSpace
namespace QG.Approximation
open ScalarModel

section Normalize

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- Gram–Schmidt in L² gives *Schwartz* vectors since each step uses a
finite span. Both assertions about spans are algebraic equalities. -/
theorem normalizeList (T : V →ₗ[ℝ] SliceL2) (hT : Function.Injective T)
    (f : ℕ → V) (hf : LinearIndependent ℝ f) :
    ∃ v : ℕ → V, Orthonormal ℝ (T ∘ v) ∧
      span ℝ (range v) = span ℝ (range f) ∧
      ∀ n : ℕ, span ℝ (v '' Iio n) = span ℝ (f '' Iio n) := by
  let w := gramSchmidtNormed ℝ (T ∘ f)
  have hall : span ℝ (range w) = (span ℝ (range f)).map T := by
    rw [map_span, ← range_comp]
    exact (span_gramSchmidtNormed_range (T ∘ f)).trans (span_gramSchmidt ℝ _)
  have hex (i : ℕ) : ∃ x : V, T x = w i := by
    have h : w i ∈ span ℝ (range w) := subset_span (mem_range_self _)
    rw [hall] at h
    obtain ⟨x, _, hx⟩ := h
    exact ⟨x, hx⟩
  choose v hv using hex
  have he : T ∘ v = w := funext hv
  refine ⟨v, he.symm ▸ gramSchmidtNormed_orthonormal
    (hf.map' T (LinearMap.ker_eq_bot.mpr hT)), ?_, fun n => ?_⟩
  · apply map_injective_of_injective hT
    rw [map_span, ← range_comp, he, hall]
  · apply map_injective_of_injective hT
    rw [map_span, map_span, image_image, image_image]
    change span ℝ ((T ∘ v) '' Iio n) = span ℝ ((T ∘ f) '' Iio n)
    rw [he]
    exact (span_gramSchmidtNormed _ _).trans (span_gramSchmidt_Iio ℝ _ n)

theorem slot_span (T : V →ₗ[ℝ] Slice) (f : ℕ → V) (n : ℕ) :
    span ℝ (range fun i : Fin n => T (f i)) = (span ℝ (f '' Iio n)).map T := by
  rw [map_span, image_image]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.isLt, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

end Normalize

def SplitOrtho (m : Modes) : Prop :=
  (∀ i j, flat (tensorSlot (m.tensor i)) (tensorSlot (m.tensor j)) = if i = j then 1 else 0) ∧
  (∀ i j, flat (scalarSlot (m.scalar i)) (scalarSlot (m.scalar j)) = if i = j then 1 else 0)

theorem modes_span (m : Modes) (g s : ℕ) :
    m.span g s = (span ℝ (m.tensor '' Iio g)).map tensorSlot ⊔
      (span ℝ (m.scalar '' Iio s)).map scalarSlot := by
  rw [Modes.span, span_union, ← slot_span, ← slot_span]
  rfl

theorem normalizeModes (m : Modes) :
    ∃ m' : Modes, SplitOrtho m' ∧ ∀ g s, m'.span g s = m.span g s := by
  let G := inL2.toLinearMap.comp tensorSlot
  let S := inL2.toLinearMap.comp scalarSlot
  have ig : Function.Injective G := inL2_injective.comp LinearMap.inl_injective
  have is : Function.Injective S := inL2_injective.comp LinearMap.inr_injective
  obtain ⟨g, hg, eg, pg⟩ := normalizeList G ig m.tensor m.independentG
  obtain ⟨s, hs, es, ps⟩ := normalizeList S is m.scalar m.independentS
  let m' : Modes :=
    { tensor := g
      scalar := s
      independentG := LinearIndependent.of_comp G hg.linearIndependent
      independentS := LinearIndependent.of_comp S hs.linearIndependent
      fullG := eg.symm ▸ m.fullG
      fullS := es.symm ▸ m.fullS }
  refine ⟨m', ⟨fun i j => ?_, fun i j => ?_⟩, fun a b => ?_⟩
  · exact (flat_eq_inner _ _).trans (orthonormal_iff_ite.mp hg i j)
  · exact (flat_eq_inner _ _).trans (orthonormal_iff_ite.mp hs i j)
  · rw [modes_span, modes_span]
    change (span ℝ (g '' Iio a)).map tensorSlot ⊔ (span ℝ (s '' Iio b)).map scalarSlot = _
    rw [pg, ps]

def splitFrame (m : Modes) (g s : ℕ) : Fin (g+s) → Slice :=
  Fin.append (fun i : Fin g => tensorSlot (m.tensor i)) (fun i : Fin s => scalarSlot (m.scalar i))

theorem frame_span (m : Modes) (g s : ℕ) :
    span ℝ (range (splitFrame m g s)) = m.span g s := by
  unfold Modes.span
  congr 1
  ext v
  constructor
  · rintro ⟨k, rfl⟩
    cases k using Fin.addCases with
    | left i => exact Or.inl ⟨i, by rw [splitFrame, Fin.append_left]; rfl⟩
    | right i => exact Or.inr ⟨i, by rw [splitFrame, Fin.append_right]; rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd s i, Fin.append_left _ _ i⟩
    · exact ⟨Fin.natAdd g j, Fin.append_right _ _ j⟩

def splitResolution (m : Modes) (h : SplitOrtho m) (g s : ℕ) : Resolution g s where
  modes := m
  frame := splitFrame m g s
  initial := frame_span m g s
  ortho := by
    intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [splitFrame, Fin.append_left, Fin.append_right, h.1, h.2, flat_cross,
        flat_cross']
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
      omega
    · simp [Fin.ext_iff]
      omega
    · simp [Fin.ext_iff]

end QG.Approximation
