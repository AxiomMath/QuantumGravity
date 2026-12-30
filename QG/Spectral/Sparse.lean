import QG.Spectral.Weights
import QG.Spectral.SparseUpper
import QG.Spectral.MatrixForms

/-! Sparse matrices on a Hilbert basis. The input and output weights may be
different and the graph inclusion holds for every closed extension. -/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {ι : Type} {b : HilbertBasis ι ℂ H.E}
    {T : ι → ι → ℂ} {A : PartialOp H} {N : ℕ} {C L : ℝ}

/-- A closed extension need only be specified on the individual basis vectors. -/
def MatrixColumns (A : PartialOp H) (b : HilbertBasis ι ℂ H.E) (T : ι → ι → ℂ) : Prop :=
  ∀ n, ∃ y, Graph A (b n) y ∧ ∀ m, b.repr y m = T m n

theorem MatrixColumns.action (h : MatrixColumns A b T) (s : Finset ι) (u : ι → ℂ) :
    ∃ y, Graph A (∑ i ∈ s, u i • b i) y ∧ ∀ m, b.repr y m = ∑ j ∈ s, T m j * u j := by
  choose v hv he using h
  refine ⟨_, graphSum s u hv, fun m => ?_⟩
  simp only [map_sum, map_smul, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, he, mul_comm]

theorem MatrixColumns.pair (h : MatrixColumns A b T) {s : Finset ι} {u : ι → ℂ}
    {y : H.E} (hy : Graph A (∑ i ∈ s, u i • b i) y) (v : ι → ℂ) :
    ⟪∑ i ∈ s, v i • b i, y⟫_ℂ = finiteMatrixForm s T v u := by
  obtain ⟨z, hz, he⟩ := h.action s u
  rw [graphUnique hy hz, basis_sum_pair]
  simp only [he, finiteMatrixForm, Finset.mul_sum, mul_assoc]

structure SparseMatrix (T : ι → ι → ℂ) (N : ℕ) : Prop where
  col : ∀ n, ∃ r : Finset ι, r.card ≤ N ∧ ∀ m, T m n ≠ 0 → m ∈ r
  row : ∀ m, ∃ r : Finset ι, r.card ≤ N ∧ ∀ n, T m n ≠ 0 → n ∈ r

namespace SparseMatrix

theorem ofHermitian (hT : ∀ m n, conj (T m n) = T n m)
    (hcol : ∀ n, ∃ r : Finset ι, r.card ≤ N ∧ ∀ m, T m n ≠ 0 → m ∈ r) :
    SparseMatrix T N := by
  refine ⟨hcol, fun m => ?_⟩
  obtain ⟨r, hr, hs⟩ := hcol m
  exact ⟨r, hr, fun n hn => hs n fun he => hn (by rw [← hT n m, he, map_zero])⟩

theorem mono (h : SparseMatrix T N) {B : ι → ι → ℂ}
    (hsub : ∀ m n, B m n ≠ 0 → T m n ≠ 0) : SparseMatrix B N := by
  constructor
  · intro n
    obtain ⟨r, hr, hs⟩ := h.col n
    exact ⟨r, hr, fun m hm => hs m (hsub m n hm)⟩
  · intro m
    obtain ⟨r, hr, hs⟩ := h.row m
    exact ⟨r, hr, fun n hn => hs n (hsub m n hn)⟩

theorem finiteCol (h : SparseMatrix T N) (n : ι) : ∃ s : Finset ι, ∀ m, T m n ≠ 0 → m ∈ s := by
  obtain ⟨r, _, hr⟩ := h.col n
  exact ⟨r, hr⟩

/-- From pointwise control on the nonzero entries, pass to the two full graphs.
Here d is the output scale and a is the input scale. -/
theorem graph (h : SparseMatrix T N) (hA : A.IsClosed) (hT : MatrixColumns A b T)
    {d a : ι → ℝ} (hd : ∀ i, 1 ≤ d i) {p q : ℝ} (hp : 0 ≤ p)
    (hC : 0 ≤ C) (he : ∀ i j, T i j ≠ 0 → d i ^ p * ‖T i j‖ ≤ C * |a j ^ q|)
    {x w : H.E} (hw : Graph ((weightSpectrum b a).power q) x w) :
    ∃ y, Graph A x y ∧ (weightSpectrum b d).graphBound p y (N * C * ‖w‖) := by
  have hs := weightNonnegative b d hd
  let V := inversePower (weightSpectrum b d) p
  have hNC : 0 ≤ (N : ℝ) * C := by positivity
  have hf (v : H.E) (hv : v ∈ Submodule.span ℂ (Set.range b)) (z : H.E)
      (hz : Graph ((weightSpectrum b a).power q) v z) :
      ∃ u, Graph A ((1 : Op H) v) (V u) ∧ ‖u‖ ≤ N * C * ‖z‖ := by
    obtain ⟨s, f, rfl⟩ := exists_basis_sum b hv
    obtain ⟨y, hy, hy'⟩ := hT.action s f
    have hb : (weightSpectrum b d).graphBound p y (N * C * ‖z‖) := by
      refine (weightBoundIff b d p y (by positivity)).mpr fun t => ?_
      rw [mul_pow, weightSumNorm b a hz]
      simp only [hy']
      apply finiteSparseUpper T N h.col h.row (fun i => d i ^ p) (fun j => a j ^ q) C
      intro i j hij
      rw [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hd i)) _)]
      exact he i j hij
    obtain ⟨u, hu, hu'⟩ := hb
    exact ⟨u, (inversePowerGraph hs hp _ _).mp hu |>.symm ▸ hy, hu'⟩
  obtain ⟨u, hu, hb⟩ := extendCoreBound (weightCore b a q) hA (1 : Op H) V
    (inversePowerInj hs hp) hNC hf hw
  exact ⟨V u, hu, u, (inversePowerGraph hs hp _ _).mpr rfl, hb⟩

/-- A factor with entries of order r costs r levels, including fractional
levels. The constant uses the support bound once and the output exponent. -/
theorem step (h : SparseMatrix T N) (hA : A.IsClosed) (hT : MatrixColumns A b T)
    {d : ι → ℝ} (hd : ∀ i, 1 ≤ d i) (hC : 0 ≤ C) (hL : 0 ≤ L)
    {r : ℝ} (he : ∀ i j, ‖T i j‖ ≤ C * d j ^ r)
    (hr : ∀ i j, T i j ≠ 0 → d i ≤ L * d j)
    {p : ℝ} (hp : 0 ≤ p) {x w : H.E} (hw : Graph ((weightSpectrum b d).power (p + r)) x w) :
    ∃ y, Graph A x y ∧ (weightSpectrum b d).graphBound p y (N * (C * L ^ p) * ‖w‖) := by
  refine h.graph hA hT hd hp (by positivity) (fun i j hij => ?_) hw
  have hd' (k : ι) : 0 < d k := zero_lt_one.trans_le (hd k)
  rw [abs_of_nonneg (Real.rpow_nonneg (hd' j).le _), Real.rpow_add (hd' j)]
  calc
    _ ≤ (L * d j) ^ p * (C * d j ^ r) :=
      mul_le_mul (Real.rpow_le_rpow (hd' i).le (hr i j hij) hp) (he i j) (norm_nonneg _)
        (Real.rpow_nonneg (mul_nonneg hL (hd' j).le) _)
    _ = _ := by rw [Real.mul_rpow hL (hd' j).le]; ring

end SparseMatrix
end QG.Spectral
