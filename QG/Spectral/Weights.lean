import QG.Spectral.Diagonal
import QG.Spectral.Core

/-! Diagonal weights in basis coordinates, with finite-sum tests for arbitrary index sets.
In the convention the spectrum used for the scale d is d − 1. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {ι : Type} {A : PartialOp H} {v w : H.E}

/-- Coordinates of a finite vector, without a countability requirement. -/
theorem exists_basis_sum (b : HilbertBasis ι ℂ H.E)
    (hv : v ∈ Submodule.span ℂ (Set.range b)) :
    ∃ (s : Finset ι) (u : ι → ℂ), ∑ i ∈ s, u i • b i = v := by
  obtain ⟨u, hu⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  exact ⟨u.support, u, hu⟩

theorem graphSum (s : Finset ι) (u : ι → ℂ) {x y : ι → H.E}
    (h : ∀ i, Graph A (x i) (y i)) :
    Graph A (∑ i ∈ s, u i • x i) (∑ i ∈ s, u i • y i) := by
  have hg : (∑ i ∈ s, u i • (x i, y i)) ∈ A.graph :=
    A.graph.sum_mem fun i _ => A.graph.smul_mem _ (graphMem.mp (h i))
  have he : (∑ i ∈ s, u i • (x i, y i)) = (∑ i ∈ s, u i • x i, ∑ i ∈ s, u i • y i) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
  rw [he] at hg
  exact graphMem.mpr hg

variable (b : HilbertBasis ι ℂ H.E) (d : ι → ℝ)

theorem basis_sum_norm_sq (s : Finset ι) (u : ι → ℂ) :
    ‖∑ i ∈ s, u i • b i‖ ^ 2 = ∑ i ∈ s, ‖u i‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), b.orthonormal.inner_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← RCLike.inner_apply, inner_self_eq_norm_sq]

theorem basis_sum_pair (s : Finset ι) (u : ι → ℂ) (x : H.E) :
    ⟪∑ i ∈ s, u i • b i, x⟫_ℂ = ∑ i ∈ s, conj (u i) * b.repr x i := by
  simp only [sum_inner, inner_smul_left, b.repr_apply_apply]

abbrev weightSpectrum : Spectrum H := basisSpectrum b (fun i => d i - 1)

theorem weightNonnegative (hd : ∀ i, 1 ≤ d i) : (weightSpectrum b d).nonnegative :=
  (basisDiagonal b _).nonnegative (basisTotal b) fun i => sub_nonneg.mpr (hd i)

private theorem weightSymbol (p : ℝ) (i : ι) :
    powerSymbol p (d i - 1) = ↑(d i ^ p) := by
  rw [powerSymbol, add_comm, sub_add_cancel]

theorem weightGraph (p : ℝ) (v w : H.E) :
    Graph ((weightSpectrum b d).power p) v w ↔
      ∀ i, b.repr w i = (↑(d i ^ p) : ℂ) * b.repr v i := by
  simpa only [weightSymbol] using! basisGraph b (fun i => d i - 1) (powerMeas p) v w

theorem weightDomain (p : ℝ) (v : H.E) :
    v ∈ ((weightSpectrum b d).power p).domain ↔
      Summable fun i => ‖(↑(d i ^ p) : ℂ) * b.repr v i‖ ^ 2 := by
  simpa only [weightSymbol] using! basisDomain b (fun i => d i - 1) (powerMeas p) v

theorem weightMoment {p : ℝ} (h : Graph ((weightSpectrum b d).power p) v w) :
    HasSum (fun i => ‖(↑(d i ^ p) : ℂ) * b.repr v i‖ ^ 2) (‖w‖ ^ 2) := by
  simpa only [weightSymbol] using! basisMoment b (fun i => d i - 1) (powerMeas p) h

theorem weightBoundIff (p : ℝ) (v : H.E) {C : ℝ} (hc : 0 ≤ C) :
    (weightSpectrum b d).graphBound p v C ↔
      ∀ s : Finset ι, ∑ i ∈ s, ‖(↑(d i ^ p) : ℂ) * b.repr v i‖ ^ 2 ≤ C ^ 2 := by
  constructor
  · rintro ⟨w, hw, hb⟩ s
    have hm := weightMoment b d hw
    exact ((hm.summable.sum_le_tsum s fun _ _ => sq_nonneg _).trans_eq hm.tsum_eq).trans
      (pow_le_pow_left₀ (norm_nonneg _) hb 2)
  · intro h
    obtain ⟨w, hw⟩ := graphExists.mp ((weightDomain b d p v).mpr
      (summable_of_sum_le (fun _ => sq_nonneg _) h))
    exact ⟨w, hw, (sq_le_sq₀ (norm_nonneg _) hc).mp (le_of_tendsto' (weightMoment b d hw) h)⟩

theorem weightCore (p : ℝ) :
    IsGraphCore ((weightSpectrum b d).power p) (Submodule.span ℂ (Set.range b) : Set H.E) :=
  (basisDiagonal b _).core (basisTotal b) (powerMeas p)

theorem weightBasis (p : ℝ) (i : ι) :
    Graph ((weightSpectrum b d).power p) (b i) ((↑(d i ^ p) : ℂ) • b i) := by
  simpa only [weightSymbol] using! (basisDiagonal b (fun i => d i - 1)).graphAt (powerMeas p) i

theorem weightSum (p : ℝ) (s : Finset ι) (u : ι → ℂ) :
    Graph ((weightSpectrum b d).power p) (∑ i ∈ s, u i • b i)
      (∑ i ∈ s, ((↑(d i ^ p) : ℂ) * u i) • b i) := by
  simpa only [smul_smul, mul_comm] using graphSum s u (weightBasis b d p)

theorem weightSumNorm {p : ℝ} {s : Finset ι} {u : ι → ℂ}
    (h : Graph ((weightSpectrum b d).power p) (∑ i ∈ s, u i • b i) w) :
    ‖w‖ ^ 2 = ∑ i ∈ s, ‖(↑(d i ^ p) : ℂ) * u i‖ ^ 2 := by
  rw [graphUnique h (weightSum b d p s u), basis_sum_norm_sq]

variable {S : Spectrum H} {p : ℝ}

theorem inversePowerGraph (hs : S.nonnegative) (hp : 0 ≤ p) (v w : H.E) :
    Graph (S.power p) v w ↔ inversePower S p w = v := by
  simpa only [zero_smul, sub_zero] using (inversePowerAt hs hp).1 v w

theorem inversePowerInj (hs : S.nonnegative) (hp : 0 ≤ p) : Function.Injective (inversePower S p) :=
  fun _ _ he => graphUnique ((inversePowerGraph hs hp _ _).mpr rfl)
    ((inversePowerGraph hs hp _ _).mpr he.symm)

theorem inversePowerRange (hs : S.nonnegative) (hp : 0 ≤ p) :
    (inversePower S p).range = (S.power p).domain := by
  ext v
  rw [graphExists]
  exact exists_congr fun _ => (inversePowerGraph hs hp _ _).symm

theorem inversePowerSelfAdjoint (hs : S.nonnegative) (hp : 0 ≤ p) :
    IsSelfAdjoint (inversePower S p) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  exact (symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint S p))
    ((inversePowerGraph hs hp _ x).mpr rfl) ((inversePowerGraph hs hp _ y).mpr rfl)).symm

theorem unitWeight (p : ℝ) (v w : H.E) :
    Graph ((weightSpectrum b (fun _ => 1)).power p) v w ↔ v = w := by
  rw [weightGraph]
  simp only [Real.one_rpow, Complex.ofReal_one, one_mul]
  exact ⟨fun h => (b.repr.injective (lp.ext (funext h))).symm, fun h _ => by rw [h]⟩

end QG.Spectral
