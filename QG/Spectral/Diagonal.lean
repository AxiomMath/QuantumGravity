import QG.Spectral.Sectors
import QG.Spectral.Calculus
import QG.Spectral.Perturbation

/-! The diagonal graph including multiplicities. Total families can contain
whole degenerate sectors. For a Hilbert basis we also give the explicit
weighted ℓ² domain and core. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {X ι : Type} [MeasurableSpace X]
    {A : Spectral H X} {u : ι → H.E} {q : ι → X} {f : X → ℂ}

def Diagonal (A : Spectral H X) (u : ι → H.E) (q : ι → X) : Prop :=
  ∀ s, MeasurableSet s → ∀ i, A.P s (u i) = if q i ∈ s then u i else 0

namespace Diagonal

theorem graphAt (h : Diagonal A u q) (hf : Measurable f) (i : ι) :
    Graph (A.mult f) (u i) (f (q i) • u i) := by
  apply (graphCongr A hf measurable_const _).mpr (graphConst A _ (f (q i)))
  rw [Filter.EventuallyEq, ae_iff]
  have hs : MeasurableSet {x | ¬ f x = f (q i)} :=
    (measurableSet_eq_fun hf measurable_const).compl
  exact (lawZero A hs _).mpr (by simp [h _ hs])

theorem boundedAt (h : Diagonal A u q) (hf : IsBoundedBorel f) (i : ι) :
    A.bounded f (u i) = f (q i) • u i :=
  graphUnique (graphBounded A hf _) (h.graphAt hf.1 i)

theorem boundedCoeff (h : Diagonal A u q) (hf : IsBoundedBorel f) (v : H.E) (i : ι) :
    ⟪u i, A.bounded f v⟫_ℂ = f (q i) * ⟪u i, v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, boundedAdj A hf,
    h.boundedAt (bbStar hf), inner_smul_left]
  simp

theorem graph (h : Diagonal A u q) (ht : Total u) (hf : Measurable f) (v w : H.E) :
    Graph (A.mult f) v w ↔ ∀ i, ⟪u i, w⟫_ℂ = f (q i) * ⟪u i, v⟫_ℂ := by
  rw [graphBandIff A hf]
  have he (n : ℕ) (i : ι) :
      ⟪u i, A.P (band f n) w⟫_ℂ = ind (band f n) (q i) * ⟪u i, w⟫_ℂ := by
    rw [← boundedInd A (bandMeas hf n), h.boundedCoeff (indBB (bandMeas hf n))]
  constructor
  · intro hb i
    obtain ⟨n, hn⟩ := (bandMem f (q i)).exists
    have e := he n i
    rw [← hb n, h.boundedCoeff (cutBB hf n)] at e
    simpa [ind, cut, hn] using e.symm
  · intro hw n
    apply eqByTotal ht
    intro i
    rw [he, hw, h.boundedCoeff (cutBB hf n)]
    by_cases hi : q i ∈ band f n <;> simp [ind, cut, hi]

theorem core (h : Diagonal A u q) (ht : Total u) (hf : Measurable f) :
    IsGraphCore (A.mult f) (Submodule.span ℂ (Set.range u) : Set H.E) := by
  let D := Submodule.span ℂ (Set.range u)
  let E : Set (H.E × H.E) := {p | p.1 ∈ D ∧ Graph (A.mult f) p.1 p.2}
  have hd : Dense (D : Set H.E) := (totalSpan _).mp ht
  intro v w
  constructor
  · intro hv
    have hl := (bandLimit A hf v).prodMk_nhds ((graphCuts A hf v w).mp hv)
    apply isClosed_closure.mem_of_tendsto hl
    refine Eventually.of_forall fun n => ?_
    let L (x : H.E) := (A.P (band f n) x, A.bounded (cut f n) x)
    have hL : Continuous L := by unfold L; fun_prop
    have hsub : L '' (D : Set H.E) ⊆ E := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨?_, cutGraph A hf x n⟩
      change x ∈ D at hx
      have hm : D ≤ D.comap (A.P (band f n)).toLinearMap := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        change A.P (band f n) (u i) ∈ D
        rw [h _ (bandMeas hf n)]
        split
        · exact Submodule.subset_span (Set.mem_range_self i)
        · exact D.zero_mem
      exact hm hx
    exact closure_mono hsub (image_closure_subset_closure_image hL ⟨v, hd v, rfl⟩)
  · intro hv
    exact graphMem.mpr (closure_minimal (s := E) (t := ((A.mult f).graph : Set (H.E × H.E)))
      (fun _ hp => graphMem.mp hp.2) (multClosed A hf) hv)

theorem nonnegative {B : Spectrum H} {e : ι → ℝ}
    (h : Diagonal B u e) (ht : Total u) (he : ∀ i, 0 ≤ e i) : B.nonnegative := by
  apply onTotal ht
  intro i
  simp [h _ measurableSet_Iio, not_lt.mpr (he i)]

end Diagonal

variable (b : HilbertBasis ι ℂ H.E) (value : ι → X)

theorem basisTotal : Total (fun i => b i) := by
  rw [totalSpan, Submodule.dense_iff_topologicalClosure_eq_top]
  exact b.dense_span

theorem basisExists : ∃ S : Spectral H X, Diagonal S b value :=
  diagonalSpectral b value (basisTotal b) fun _ _ h => b.orthonormal.2 (ne_of_apply_ne _ h)

/-- Resolution of any labelled Hilbert basis on the original space. -/
def basisResolution : Spectral H X := (basisExists b value).choose

theorem basisDiagonal : Diagonal (basisResolution b value) b value :=
  (basisExists b value).choose_spec

theorem basisGraph (hf : Measurable f) (v w : H.E) :
    Graph ((basisResolution b value).mult f) v w ↔
      ∀ i, b.repr w i = f (value i) * b.repr v i := by
  simp only [b.repr_apply_apply]
  exact (basisDiagonal b value).graph (basisTotal b) hf v w

abbrev basisSpectrum (e : ι → ℝ) : Spectrum H := basisResolution b e

theorem basisOperator (e : ι → ℝ) (v w : H.E) :
    Graph (basisSpectrum b e).operator v w ↔
      ∀ i, b.repr w i = (e i : ℂ) * b.repr v i :=
  basisGraph b e freqMeas v w

theorem basisDomain (hf : Measurable f) (v : H.E) :
    v ∈ ((basisResolution b value).mult f).domain ↔
      Summable (fun i => ‖f (value i) * b.repr v i‖ ^ 2) := by
  let d i := f (value i) * b.repr v i
  have he : Memℓp d 2 ↔ Summable (fun i => ‖d i‖ ^ 2) := by
    rw [memℓp_gen_iff (by norm_num)]
    norm_num
  rw [graphExists, ← he]
  constructor
  · rintro ⟨w, hw⟩
    have h : ⇑(b.repr w) = d := funext ((basisGraph b value hf v w).mp hw)
    rw [← h]
    exact lp.memℓp _
  · intro h
    refine ⟨b.repr.symm ⟨d, h⟩, (basisGraph b value hf v _).mpr fun i => ?_⟩
    rw [b.repr.apply_symm_apply]

theorem basisMoment (hf : Measurable f) {v w : H.E}
    (h : Graph ((basisResolution b value).mult f) v w) :
    HasSum (fun i => ‖f (value i) * b.repr v i‖ ^ 2) (‖w‖ ^ 2) := by
  have hs := ((basisDomain b value hf v).mp h.choose).hasSum
  have hn := lp.norm_rpow_eq_tsum (by norm_num) (b.repr w)
  norm_num [LinearIsometryEquiv.norm_map] at hn
  convert hs using 1
  exact hn.trans (tsum_congr fun i => by rw [(basisGraph b value hf v w).mp h i])

end QG.Spectral
