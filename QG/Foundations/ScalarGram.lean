import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.UniformSpace.UniformApproximation

open Filter UniformSpace
open scoped InnerProductSpace ComplexOrder ComplexConjugate Topology

/- A scalar kernel with arbitrary index set. The separation quotient is taken by the
completion. The lemma `sameVector_iff` identifies its null space. -/

noncomputable section
namespace QG

variable {X : Type*}

def form (K : Matrix X X ℂ) (f g : X →₀ ℂ) : ℂ :=
  f.sum fun i a => g.sum fun j b => conj a * K i j * b

theorem form_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : X → E) (f g : X →₀ ℂ) :
    form (Matrix.gram ℂ v) f g =
      ⟪Finsupp.linearCombination ℂ v f, Finsupp.linearCombination ℂ v g⟫_ℂ := by
  simp only [form, Finsupp.linearCombination_apply, Finsupp.sum, Matrix.gram_apply]
  rw [sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The family of word vectors can be infinite even at a single cutoff. -/
theorem gram_positive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : X → E) : (Matrix.gram ℂ v).PosSemidef := by
  refine ⟨Matrix.isHermitian_gram ℂ v, fun f => ?_⟩
  change 0 ≤ form (Matrix.gram ℂ v) f f
  rw [form_gram, ← inner_self_ofReal_norm]
  apply Complex.zero_le_real.mpr
  simp

/-- K1, pointwise part. The spaces can change with every index and the
    filter can include a uniform nuisance parameter. -/
theorem limit_positive {ι : Type*} {l : Filter ι} [l.NeBot]
    {E : ι → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℂ (E a)]
    (v : ∀ a, X → E a) {K : Matrix X X ℂ}
    (h : ∀ i j, Tendsto (fun a => ⟪v a i, v a j⟫_ℂ) l (𝓝 (K i j))) :
    K.PosSemidef := by
  have hK : Tendsto (fun a => Matrix.gram ℂ (v a)) l (𝓝 K) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)
  exact Matrix.posSemidef_is_closed.mem_of_tendsto hK
    (.of_forall fun a => gram_positive (v a))

structure Kernel (X : Type*) where
  matrix : Matrix X X ℂ
  positive : matrix.PosSemidef

namespace Kernel

variable (K : Kernel X)

/-- Formal vectors carry the Gram seminorm, which may vanish away from zero. -/
abbrev Raw (_ : Kernel X) := X →₀ ℂ

instance preInner : PreInnerProductSpace.Core ℂ (Raw K) where
  inner := form K.matrix
  conj_inner_symm f g := by
    unfold form
    rw [Finsupp.sum_comm]
    simp only [Finsupp.sum, map_sum, map_mul, starRingEnd_self_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show conj (K.matrix j i) = K.matrix i j from K.positive.1.apply i j]
    ring
  re_inner_nonneg f := (Complex.nonneg_iff.mp (K.positive.2 f)).1
  add_left f g h := by
    unfold form
    rw [Finsupp.sum_add_index'] <;> simp [add_mul, Finsupp.sum_add]
  smul_left f g c := by
    unfold form
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, mul_assoc]

instance semiNorm : SeminormedAddCommGroup (Raw K) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance innerSpace : InnerProductSpace ℂ (Raw K) :=
  .ofCore (preInner K)

abbrev Space := Completion (Raw K)

def vector (i : X) : K.Space := (Finsupp.single i 1 : Raw K)

theorem inner_raw (f g : Raw K) : ⟪f, g⟫_ℂ = form K.matrix f g := rfl

theorem sameVector_iff (f g : Raw K) :
    (f : K.Space) = (g : K.Space) ↔ form K.matrix (f - g) (f - g) = 0 := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), ← Completion.coe_sub,
    Completion.inner_coe, inner_raw]

@[simp] theorem inner_vector (i j : X) : ⟪K.vector i, K.vector j⟫_ℂ = K.matrix i j := by
  simp [vector, Completion.inner_coe, inner_raw, form]

theorem vector_sum (f : Raw K) :
    (f : K.Space) = Finsupp.linearCombination ℂ K.vector f := by
  induction f using Finsupp.induction_linear with
  | zero => rw [Completion.coe_zero, map_zero]
  | add f g hf hg => rw [Completion.coe_add, map_add, hf, hg]
  | single i a =>
    rw [Finsupp.linearCombination_single, ← Finsupp.smul_single_one i a, Completion.coe_smul]
    rfl

theorem total : DenseRange (Finsupp.linearCombination ℂ K.vector) := by
  rw [← funext K.vector_sum]
  exact Completion.denseRange_coe (α := K.Raw)

theorem eq_of_inner_vector {x y : K.Space}
    (h : ∀ i, ⟪K.vector i, x⟫_ℂ = ⟪K.vector i, y⟫_ℂ) : x = y := by
  apply K.total.eq_of_inner_right ℂ
  intro f
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_smul_left, h]

/-- Induction on a closed linear property of completed vectors. -/
theorem induction {P : K.Space → Prop} (hclosed : IsClosed {v | P v})
    (hzero : P 0) (hadd : ∀ v w, P v → P w → P (v + w))
    (hsmul : ∀ a : ℂ, ∀ i, P (a • K.vector i)) (x : K.Space) : P x := by
  refine Completion.induction_on x hclosed fun f => ?_
  rw [vector_sum]
  induction f using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add f g hf hg => rw [map_add]; exact hadd _ _ hf hg
  | single i a => rw [Finsupp.linearCombination_single]; exact hsmul a i

/-- A map of the index set preserving the kernel gives a linear isometry.
    Surjectivity of a word prefix is needed only modulo null vectors. -/
def onRaw (p : X → X) (hp : ∀ i j, K.matrix (p i) (p j) = K.matrix i j) :
    K.Raw →ₗᵢ[ℂ] K.Space where
  toLinearMap := Finsupp.linearCombination ℂ (K.vector ∘ p)
  norm_map' f := by
    have he : Matrix.gram ℂ (K.vector ∘ p) = K.matrix := by
      ext i j
      exact (K.inner_vector (p i) (p j)).trans (hp i j)
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) f,
      ← form_gram, he, inner_raw]

def lift (p : X → X) (hp : ∀ i j, K.matrix (p i) (p j) = K.matrix i j) :
    K.Space →ₗᵢ[ℂ] K.Space :=
  (K.onRaw p hp).fromCompletion

@[simp] theorem lift_vector (p hp) (i : X) :
    K.lift p hp (K.vector i) = K.vector (p i) := by
  rw [lift, vector, LinearIsometry.fromCompletion_apply_coe]
  change Finsupp.linearCombination ℂ (K.vector ∘ p) (Finsupp.single i 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

theorem lift_surjective (p hp) (q : X → X)
    (hundo : ∀ i j, K.matrix i (p (q j)) = K.matrix i j) :
    Function.Surjective (K.lift p hp) := by
  apply K.induction (P := fun v => v ∈ Set.range (K.lift p hp))
  · exact (K.lift p hp).isometry.isClosedEmbedding.isClosed_range
  · exact ⟨0, map_zero _⟩
  · rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨v + w, map_add _ _ _⟩
  · intro a j
    refine ⟨a • K.vector (q j), ?_⟩
    rw [map_smul, lift_vector]
    congr 1
    apply K.eq_of_inner_vector
    intro i
    simp only [inner_vector, hundo]

def unitary (p : X → X) (hp : ∀ i j, K.matrix (p i) (p j) = K.matrix i j)
    (q : X → X) (hundo : ∀ i j, K.matrix i (p (q j)) = K.matrix i j) : K.Space ≃ₗᵢ[ℂ] K.Space :=
  LinearIsometryEquiv.ofSurjective (K.lift p hp) (K.lift_surjective p hp q hundo)

@[simp] theorem unitary_vector (p hp q hundo) (i : X) :
    K.unitary p hp q hundo (K.vector i) = K.vector (p i) :=
  K.lift_vector p hp i

/-- One moving prefix on one fixed suffix suffices. -/
theorem continuous_orbit {S : Type*} [TopologicalSpace S] (p : S → X → X)
    (A : S → (K.Space ≃ₗᵢ[ℂ] K.Space))
    (ha : ∀ s i, A s (K.vector i) = K.vector (p s i))
    (hk : ∀ i t, Continuous fun s => K.matrix (p s i) (p t i))
    (v : K.Space) : Continuous fun s => A s v := by
  have hcol (i : X) : Continuous fun s => A s (K.vector i) := by
    refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_dist_tendsto_zero.mpr ?_
    have hd : Continuous fun s => dist (A s (K.vector i)) (A t (K.vector i)) := by
      have hs (s : S) : dist (A s (K.vector i)) (A t (K.vector i)) =
          Real.sqrt (‖K.vector i‖ ^ 2 - 2 * (K.matrix (p s i) (p t i)).re +
            ‖K.vector i‖ ^ 2) := by
        rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (_ - _)), norm_sub_sq (𝕜 := ℂ),
          (A s).norm_map, (A t).norm_map, ha, ha, inner_vector]
        rfl
      simp_rw [hs]
      exact Real.continuous_sqrt.comp
        ((continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp (hk i t)))).add
          continuous_const)
    simpa using hd.tendsto t
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε, hε, sub⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp K.total v ε hε
  refine ⟨fun s => A s (Finsupp.linearCombination ℂ K.vector f), ?_, ?_⟩
  · simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    exact continuous_finsetSum _ fun i _ => (hcol i).const_smul (f i)
  · intro s
    exact sub (by rw [(A s).isometry.dist_eq]; exact hf)

end Kernel
end QG
