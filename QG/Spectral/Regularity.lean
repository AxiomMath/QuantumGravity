import QG.Spectral.MatrixDomain
import QG.Spectral.Galerkin
import QG.Spectral.FiniteSolve

/-! Weighted Galerkin estimates on the maximal operator graph. Finite
equations control both the form norm and the higher weight. Weak compactness
and the form core identify a solution on the full domain. -/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {ι : Type} {b : HilbertBasis ι ℂ H.E} {S : Spectrum H}
    {T : ι → ι → ℂ} {d a : ι → ℝ} {N p : ℕ} {c C L M : ℝ}

theorem MatrixRealization.test (h : MatrixRealization S b T) {u : ι → H.E}
    (hu : ∀ i, Graph S.operator (b i) (u i)) (v w : H.E) :
    Graph S.operator v w ↔ v ∈ S.root.domain ∧ ∀ i, ⟪u i,v⟫_ℂ = b.repr w i := by
  constructor
  · intro hw
    refine ⟨operatorToRoot h.nonnegative hw.choose, fun i => ?_⟩
    rw [b.repr_apply_apply]
    exact symmetricPair (realSymmetric S (f := id) measurable_id) (hu i) hw
  · rintro ⟨hv, ht⟩
    have hs : IsSelfAdjoint S.root := S.real Real.sqrt (by fun_prop)
    obtain ⟨z, hz⟩ := graphExists.mp hv
    apply (rootSquare h.nonnegative v w).mpr
    refine ⟨z, hz, (h.core.test hs _ _).mpr ?_⟩
    intro x hx y hy
    obtain ⟨s, f, rfl⟩ := exists_basis_sum b hx
    obtain ⟨y', hy', he⟩ := (rootSquare h.nonnegative _ _).mp (graphSum s f hu)
    rw [graphUnique hy hy', symmetricPair (symmetricOfSelfAdjoint hs) hz he]
    have hpair (i : ι) : ⟪w,b i⟫_ℂ = ⟪v,u i⟫_ℂ := by
      simpa only [b.repr_apply_apply, inner_conj_symm] using congrArg (starRingEnd ℂ) (ht i).symm
    simp only [inner_sum, inner_smul_right, hpair]

/-- Volume I · Squared-ratio hypothesis at a single order. The finite partial sums cover
the full column because the matrix columns have finite support. -/
def RegularColumns (T : ι → ι → ℂ) (d a : ι → ℝ) (c : ℝ) (p : ℕ) (E : Finset ι) : Prop :=
  ∀ (s : Finset ι) n, n ∉ E →
    ∑ m ∈ s, ‖T m n‖ / d n * ((a m / a n) ^ ((p : ℝ) - 1 / 2) - 1) ^ 2 ≤ c / 2

def regularityConstant (N : ℕ) (c C L M : ℝ) (p : ℕ) : ℝ :=
  Real.sqrt (finitePowerSolveConstant c (sparseExceptionalConstant N C L M p))

private theorem CoerciveMatrix.finiteSolution (h : CoerciveMatrix T d N c C L)
    (b : HilbertBasis ι ℂ H.E) (ha : ∀ i, 1 ≤ a i) (had : ∀ i, a i ≤ d i)
    (hp : 1 ≤ p) {E : Finset ι} (hl : ∀ i ∈ E, d i ≤ M) (hr : RegularColumns T d a c p E)
    {f w : H.E} (hw : Graph ((weightSpectrum b a).power (p - 1 : ℕ)) f w) (s : Finset ι) :
    ∃ (u : ι → ℂ) (z : H.E), (∀ i ∈ s, ∑ j ∈ s, T i j * u j = b.repr f i) ∧
      Graph ((weightSpectrum b a).power p) (∑ i ∈ s, u i • b i) z ∧
      ‖z‖ ≤ regularityConstant N c C L M p * ‖w‖ := by
  have hC := sparseExceptionalConstant_nonneg N (L := L) (M := M) h.entryConst p
  have hK := finitePowerSolveConstant_nonneg h.pos hC
  obtain ⟨u, hu, hb⟩ := finitePowerSolve s E T h.hermitian d a ha had h.pos hC p hp
    (fun n _ => hr s n)
    (fun n _ => finiteSparseExceptional T N h.col d a ha had h.entryConst h.ratioConst
      h.entry h.ratio p hp s E hl n) (h.coercive s) (fun i => b.repr f i)
  have hz := weightSum b a p s u
  refine ⟨u, _, hu, hz, (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
    (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_⟩
  rw [weightSumNorm b a hz, mul_pow, Real.sq_sqrt hK]
  have hm := weightMoment b a hw
  have hh := (hm.summable.sum_le_tsum s fun _ _ => sq_nonneg _).trans_eq hm.tsum_eq
  simp only [Real.rpow_natCast] at hh ⊢
  exact hb.trans (mul_le_mul_of_nonneg_left hh hK)

/-- The graph solution is obtained by simultaneous closed constraints.
The finite-section equation is tested only against the selected basis rows. -/
theorem CoerciveMatrix.solve (h : CoerciveMatrix T d N c C L)
    (hs : MatrixRealization S b T) (ha : ∀ i, 1 ≤ a i) (had : ∀ i, a i ≤ d i)
    (hp : 1 ≤ p) {E : Finset ι} (hl : ∀ i ∈ E, d i ≤ M) (hr : RegularColumns T d a c p E)
    {f w : H.E} (hw : Graph ((weightSpectrum b a).power (p - 1 : ℕ)) f w) :
    ∃ v, Graph S.operator v f ∧
      (weightSpectrum b a).graphBound p v (regularityConstant N c C L M p * ‖w‖) := by
  choose u hu _ using hs.columns
  let K := regularityConstant N c C L M p * ‖w‖
  suffices ∀ s : Finset ι, ∃ x y z : H.E, Graph S.root x y ∧
      Graph ((weightSpectrum b a).power p) x z ∧ ‖x‖ ≤ K ∧
      ‖y‖ ≤ Real.sqrt (K * ‖f‖) ∧ ‖z‖ ≤ K ∧ ∀ i ∈ s, ⟪u i,x⟫_ℂ = b.repr f i by
    obtain ⟨x, y, z, hx, hz, _, _, hb, ht⟩ :=
      exists_graph_of_finite_inner_tests u (multClosed S radMeas)
        (powerClosed _ _) (fun i => b.repr f i) this
    exact ⟨x, (hs.test hu _ _).mpr ⟨hx.choose, ht⟩, z, hz, hb⟩
  intro s
  obtain ⟨a', z, he, hz, hb⟩ := h.finiteSolution b ha had hp hl hr hw s
  let x := ∑ i ∈ s, a' i • b i
  have hx : ‖x‖ ≤ K :=
    (powerExpansive (weightNonnegative b a ha) (Nat.cast_nonneg p) hz).trans hb
  obtain ⟨g, hg, hc⟩ := hs.columns.action s a'
  obtain ⟨y, hy, _⟩ := (rootSquare hs.nonnegative _ _).mp hg
  have he' (i : ι) (hi : i ∈ s) : b.repr g i = b.repr f i := (hc i).trans (he i hi)
  refine ⟨x, y, z, hy, hz, hx, ?_, hb, fun i hi => ?_⟩
  · have hpair : ⟪x,g⟫_ℂ = ⟪x,f⟫_ℂ := by
      rw [basis_sum_pair, basis_sum_pair]
      exact Finset.sum_congr rfl fun i hi => by rw [he' i hi]
    apply Real.le_sqrt_of_sq_le
    rw [rootNormPair hs.nonnegative hy hg, hpair]
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  · rw [symmetricPair (realSymmetric S (f := id) measurable_id) (hu i) hg,
      ← b.repr_apply_apply]
    exact he' i hi

/-- Gain one power on the true graph, with all constants independent of the
finite section, index set and choice of realization. -/
theorem CoerciveMatrix.gain (h : CoerciveMatrix T d N c C L)
    (hs : MatrixRealization S b T) (ha : ∀ i, 1 ≤ a i) (had : ∀ i, a i ≤ d i)
    (hp : 1 ≤ p) {E : Finset ι} (hl : ∀ i ∈ E, d i ≤ M) (hr : RegularColumns T d a c p E)
    {v f w : H.E} (hv : Graph S.operator v f)
    (hw : Graph ((weightSpectrum b a).power (p - 1 : ℕ)) f w) :
    (weightSpectrum b a).graphBound p v (regularityConstant N c C L M p * ‖w‖) := by
  obtain ⟨x, hx, hb⟩ := h.solve hs ha had hp hl hr hw
  rwa [hs.inverseUnique h hv hx]

end QG.Spectral
