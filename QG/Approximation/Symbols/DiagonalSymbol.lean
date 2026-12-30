import QG.Approximation.Symbols.SymbolCoordinates
import QG.Oscillator.Family

/-! A diagonal substitution acts separately at each exponent. Its scalars may vanish, which includes deletion of a missing species. -/

noncomputable section
open Filter Set MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {n d : ℕ}

theorem family_real {T : Type*} [TopologicalSpace T] {P : T → PhasePoly n}
    (hd : ∀ t, (P t).totalDegree ≤ d)
    (h : ∀ x, Continuous fun t => eval (realPoint x) (P t)) :
    SymbolFamily P :=
  SymbolFamily.of_coeff hd (continuous_coeff hd h)

theorem product_letters {M : Type*} [CommMonoid M] {ι : Type*} (m : ι →₀ ℕ) (f : ι → M) :
    (m.toMultiset.toList.map f).prod = m.prod fun i n => f i ^ n := by
  classical
  rw [Multiset.prod_map_toList]
  induction m using Finsupp.induction with
  | zero => simp [Finsupp.toMultiset_zero]
  | single_add i k m _ _ ih =>
    rw [Finsupp.toMultiset_add,Multiset.map_add,Multiset.prod_add,ih,
      Finsupp.toMultiset_single,← Multiset.coe_mapAddMonoidHom,map_nsmul,
      Multiset.prod_nsmul,Multiset.coe_mapAddMonoidHom,Multiset.map_singleton,
      Multiset.prod_singleton,Finsupp.prod_add_index' (fun _ => pow_zero _)
        (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun j a => f j ^ a) (pow_zero _)]

def diagonalMap (u : Variable n → ℂ) : PhasePoly n →ₐ[ℂ] PhasePoly n :=
  aeval fun v => C (u v) * X v

theorem diagonal_X (u : Variable n → ℂ) (v : Variable n) :
    diagonalMap u (X v) = C (u v) * X v := aeval_X _ _

theorem diagonal_monomial (u : Variable n → ℂ) (m : Variable n →₀ ℕ) (a : ℂ) :
    diagonalMap u (monomial m a) = monomial m (a * m.prod fun v k => u v ^ k) := by
  rw [monomial_eq,monomial_eq,Finsupp.prod_pow,Finsupp.prod_pow,
    map_mul,MvPolynomial.algHom_C,map_prod,map_mul,map_prod,mul_assoc,← Finset.prod_mul_distrib]
  simp only [map_pow,diagonal_X,mul_pow]
  rfl

theorem diagonal_coeff (u : Variable n → ℂ) (P : PhasePoly n) (m : Variable n →₀ ℕ) :
    (diagonalMap u P).coeff m = P.coeff m * (m.toMultiset.toList.map u).prod := by
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  simp_rw [diagonal_monomial,coeff_monomial]
  rw [Finset.sum_ite_eq',product_letters]
  split
  · rfl
  rename_i h
  rw [notMem_support_iff.mp h,zero_mul]

theorem diagonal_degree (u : Variable n → ℂ) (P : PhasePoly n) (d : ℕ) :
    diagonalMap u (homogeneousComponent d P) =
      homogeneousComponent d (diagonalMap u P) := by
  ext1 m
  rw [diagonal_coeff,coeff_homogeneousComponent,coeff_homogeneousComponent,diagonal_coeff]
  split <;> simp

theorem diagonal_eval (u z : Variable n → ℂ) (P : PhasePoly n) :
    eval z (diagonalMap u P) = eval (fun i => u i * z i) P := by
  have h : (aeval (R := ℂ) z).comp (diagonalMap u) =
      aeval (R := ℂ) (fun i => u i * z i) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,diagonal_X,map_mul,aeval_C,aeval_X]
    rfl
  simpa only [AlgHom.comp_apply,aeval_eq_eval] using DFunLike.congr_fun h P

theorem family_map {T : Type*} [TopologicalSpace T] {m : ℕ} {P : T → PhasePoly n}
    (h : SymbolFamily P) (L : PhasePoly n →ₗ[ℂ] PhasePoly m) :
    SymbolFamily fun t => L (P t) := by
  induction h with
  | term p hc => simp only [map_smul]; exact .term _ hc
  | add _ _ ih ih' => simp only [map_add]; exact ih.add ih'

theorem family_smul {T : Type*} [TopologicalSpace T] {P : T → PhasePoly n}
    (h : SymbolFamily P) {f : T → ℂ} (hf : Continuous f) :
    SymbolFamily fun t => f t • P t := by
  induction h with
  | term p hc => simp only [smul_smul]; exact .term _ (hf.mul hc)
  | add _ _ ih ih' => simp only [smul_add]; exact ih.add ih'

end QG.Approximation
