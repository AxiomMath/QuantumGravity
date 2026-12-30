import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Algebra.Group.Submonoid.Membership

/-! Countable Hilbert coordinates for the actual internal Cartesian fibre. -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace QG.ScalarModel
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Binding.BindingSourceBasis

private theorem lp_separable {ι : Type*} [Countable ι] (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, SeparableSpace (E i)] :
    SeparableSpace (lp E 2) := by
  choose D hc hd using fun i => exists_countable_dense (E i)
  let S : Set (lp E 2) := ⋃ i, lp.single 2 i '' D i
  let C := AddSubmonoid.closure S
  have hSc : S.Countable := Set.countable_iUnion fun i => (hc i).image _
  let : Countable S := hSc.to_subtype
  have hCc : (C : Set (lp E 2)).Countable := by
    dsimp [C]
    rw [AddSubmonoid.closure_eq_mrange]
    exact Set.countable_range (FreeAddMonoid.lift ((↑) : S → lp E 2))
  refine ⟨⟨C, hCc, fun f => ?_⟩⟩
  change f ∈ (C.topologicalClosure : Set (lp E 2))
  have hs (i : ι) (a : E i) : lp.single 2 i a ∈ C.topologicalClosure :=
    closure_mono
      (fun _ hx => AddSubmonoid.subset_closure ((subset_iUnion (fun k => lp.single 2 k '' D k) i) hx))
      (mem_closure_image (lp.isometry_single (p := 2) i).continuous.continuousAt (hd i a))
  exact C.isClosed_topologicalClosure.mem_of_tendsto (lp.hasSum_single (by norm_num) f)
    (Eventually.of_forall fun s => AddSubmonoid.sum_mem _ fun i _ => hs i (f i))

private instance fibreSeparability (n : ℕ) : SeparableSpace (BindingSourceFubini.Fibre n) := by
  have : SecondCountableTopology (BindingSourceFubini.Fibre n) := by
    change SecondCountableTopology (Lp ℂ 2 (volume : Measure (Shell n)))
    let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
    infer_instance
  infer_instance

/-- The full internal space is separable across all labelled spins and
positive-particle occupations. -/
theorem internalSeparable : SeparableSpace BindingSourceBundle.InternalFibre := by
  let (n : ℕ) : SeparableSpace (BindingSourceBundle.OccupationFibre n) :=
    lp_separable (fun _ : Spins (n + 1) => BindingSourceFubini.Fibre n)
  exact lp_separable BindingSourceBundle.OccupationFibre

private theorem countable_hilbertBasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] {ι : Type*}
    (b : HilbertBasis ι ℂ H) : Countable ι := by
  obtain ⟨D, hD, hd⟩ := exists_countable_dense H
  have hnear (i : ι) : ∃ w : D, dist (b i) w < 1/3 := by
    obtain ⟨w, hw, hdw⟩ := Metric.mem_closure_iff.mp (hd (b i)) (1/3) (by norm_num)
    exact ⟨⟨w, hw⟩, hdw⟩
  choose w hw using hnear
  let : Countable D := hD.to_subtype
  apply Function.Injective.countable (f := w)
  intro i j hij
  by_contra hn
  have hc : dist (b i) (b j) < 1 := by
    have h₁ := hw i
    have h₂ := hw j
    rw [← hij, dist_comm (b j)] at h₂
    linarith [dist_triangle (b i) (w i : H) (b j)]
  rw [dist_eq_norm] at hc
  have hsq : ‖b i - b j‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.1, b.orthonormal.1, b.orthonormal.2 hn]
    norm_num
  nlinarith only [hc, hsq, norm_nonneg (b i - b j)]

private theorem exists_basis :
    ∃ S : Set BindingSourceBundle.InternalFibre,
      S.Countable ∧ Nonempty (HilbertBasis S ℂ BindingSourceBundle.InternalFibre) := by
  let := internalSeparable
  obtain ⟨S, b, _⟩ := exists_hilbertBasis ℂ BindingSourceBundle.InternalFibre
  exact ⟨S, countable_hilbertBasis b, ⟨b⟩⟩

/-- One countable coordinate set for all physical source heads. -/
def index : Set BindingSourceBundle.InternalFibre := exists_basis.choose

instance indexCountable : Countable index := exists_basis.choose_spec.1

/-- The countable Hilbert basis of the exact internal fibre used by the
orientation lift. -/
def basis : HilbertBasis index ℂ BindingSourceBundle.InternalFibre :=
  Classical.choice exists_basis.choose_spec.2

/-- A coordinate fits in one slot of either of the canonical vacancy banks. -/
def slot : index ↪ ℕ :=
  (nonempty_embedding_nat index).some

end QG.Scalar.Binding.BindingSourceBasis
