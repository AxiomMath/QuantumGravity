import QG.Approximation.Regulators.FiniteLines
import QG.Approximation.Regulators.Benchmark

/-! Real signed eigenvectors in a common occupation band give precisely the matrices used in the geometric construction. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

structure Levels (k : ℕ) where
  base : Fin k
  val : Fin k → ℝ
  nonneg : ∀ a, 0 ≤ val a
  zero : val base = 0
  sign : Fin k → ℂ
  parity : ∀ a, sign a = 1 ∨ sign a = -1
  even : sign base = 1

variable {H : Hilbert} {k n r : ℕ} {σ : Fin n → ℂ} {d : Levels k}
    {b : HilbertBasis (Occupation n) ℂ H.E} {v : Fin k → H.E} {x : H.E}

def BandSupport (b : HilbertBasis (Occupation n) ℂ H.E) (r : ℕ) (x : H.E) :=
  ∀ i, r < level i → b.repr x i = 0

theorem BandSupport.eq_sum (h : BandSupport b r x) : bandVector b r (b.repr x) = x := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [repr_bandVector]
  split
  · rfl
  exact (h _ (lt_of_not_ge ‹_›)).symm

structure SignedLine (b : HilbertBasis (Occupation n) ℂ H.E) (σ : Fin n → ℂ)
    (s : ℂ) (x : H.E) : Prop where
  real : ∀ i, conj (b.repr x i) = b.repr x i
  sign : ∀ i, occSign σ i * b.repr x i = s * b.repr x i

structure Listed (b : HilbertBasis (Occupation n) ℂ H.E) (σ : Fin n → ℂ) (r : ℕ)
    (d : Levels k) (v : Fin k → H.E) : Prop where
  ortho : Orthonormal ℂ v
  band : ∀ a, BandSupport b r (v a)
  signed : ∀ a, SignedLine b σ (d.sign a) (v a)

def lineMatrix (b : HilbertBasis (Occupation n) ℂ H.E) (d : Levels k)
    (v : Fin k → H.E) : QG.Oscillator.Entries n :=
  fun i j => ∑ a, (d.val a : ℂ) * b.repr (v a) i * b.repr (v a) j

namespace Listed

variable (h : Listed b σ r d v)
include h

theorem matrix : BandMatrix σ r (lineMatrix b d v) := by
  constructor
  · intro i j
    change conj (lineMatrix b d v i j) = _
    simp only [lineMatrix,map_sum,map_mul,Complex.conj_ofReal,fun a => (h.signed a).real]
  · intro i j
    exact Finset.sum_congr rfl (fun a _ => mul_right_comm ..)
  · intro i j
    rw [lineMatrix,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have hs : d.sign a * d.sign a = 1 := by rcases d.parity a with h|h <;> simp [h]
    rw [show occSign σ i * occSign σ j *
        ((d.val a:ℂ) * b.repr (v a) i * b.repr (v a) j) =
        (d.val a:ℂ) * (occSign σ i * b.repr (v a) i) * (occSign σ j * b.repr (v a) j) by ring,
      (h.signed a).sign,(h.signed a).sign]
    linear_combination ((d.val a:ℂ) * b.repr (v a) i * b.repr (v a) j) * hs
  intro i j hn
  constructor
  · by_contra! hi
    apply hn
    simp [lineMatrix,fun a => h.band a i hi]
  by_contra! hj
  apply hn
  simp [lineMatrix,fun a => h.band a j hj]

theorem columns {E : Spectrum H} (he : LineLaw v d.val E) :
    MatrixColumns E.operator b (lineMatrix b d v) := by
  intro j
  refine ⟨_,he.energy (b j),fun i => ?_⟩
  simp only [lineSum,map_sum,map_smul,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,lineMatrix]
  apply Finset.sum_congr rfl
  intro a _
  have ht : ⟪v a,b j⟫_ℂ = b.repr (v a) j :=
    by rw [← inner_conj_symm,← b.repr_apply_apply,(h.signed a).real]
  rw [ht,mul_right_comm]

theorem input {E : Spectrum H} (he : LineLaw v d.val E) :
    BandInput σ r (lineMatrix b d v) (b.repr (v d.base)) := by
  have hc := h.columns he
  have ht := (h.band d.base).eq_sum
  refine ⟨h.matrix,fun u => ?_,fun i _ => ?_,?_,(h.signed _).real,fun i => ?_⟩
  · have hg := he.energy (bandVector b r u)
    rw [← hc.pair (s := lowBand n r) (u := u) hg]
    exact (nonnegative_iff E).mp he.positive _ _ hg
  · obtain ⟨y,hy,hy'⟩ := hc.action (lowBand n r) (b.repr (v d.base))
    change Graph _ (bandVector _ _ _) _ at hy
    rw [ht] at hy
    rw [← hy',graphUnique hy (he.energy _),lineSum_apply h.ortho,d.zero,Complex.ofReal_zero,
      zero_smul,map_zero,lp.coeFn_zero,Pi.zero_apply]
  · rw [← basis_sum_norm_sq b]
    change ‖bandVector _ _ _‖^2 = _
    rw [ht,h.ortho.1,one_pow]
  rw [(h.signed _).sign,d.even,one_mul]

end Listed
end QG.Approximation
