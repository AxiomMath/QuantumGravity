import QG.Recognition.Records
import QG.Foundations.ScalarGram

/-! Normal event maps on global algebras. The kernel of their matrix
entries will give a common dilation at all finite idle dimensions. -/

noncomputable section
open InnerProductSpace NormedSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology ComplexOrder
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert}

theorem pureRead (v : H.E) (hv : ‖v‖ = 1) (T : Op H) :
    (Density.pure v hv).read T = ⟪v,T v⟫_ℂ := by
  rw [Density.read, tsum_eq_single 0]
  · simp [Density.pure]
  intro i hi
  simp [Density.pure, hi]

theorem normalizedEntry (v : H.E) (hv : v ≠ 0) (T : Op H) :
    ⟪v,T v⟫_ℂ = (‖v‖ : ℂ) ^ 2 * (Density.pure (normalize v) (norm_normalize hv)).read T := by
  rw [pureRead]
  have h : (‖v‖ : ℂ) • normalize v = v := by rw [Complex.coe_smul, norm_smul_normalize]
  conv_lhs => rw [← h, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [sq, mul_assoc]

variable (M : Operation H K)

theorem vectorNormal (x : H.E) :
    ∃ v : ℕ → K.E, Summable (fun n => ‖v n‖ ^ 2) ∧ (∑' n, ‖v n‖ ^ 2) ≤ ‖x‖ ^ 2 ∧
      ∀ T, ⟪x,M.pull T x⟫_ℂ = ∑' n, ⟪v n,T (v n)⟫_ℂ := by
  by_cases h : x = 0
  · exact ⟨fun _ => 0, by simp, by simp, by simp [h]⟩
  obtain ⟨v, hs, hb, he⟩ := M.normal (Density.pure (normalize x) (norm_normalize h))
  refine ⟨fun n => (‖x‖ : ℂ) • v n, ?_, ?_, fun T => ?_⟩
  · simpa only [normScaled] using hs.mul_left (‖x‖ ^ 2)
  · simp only [normScaled, tsum_mul_left]
    exact mul_le_of_le_one_right (sq_nonneg _) hb
  rw [normalizedEntry _ h, he]
  simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, tsum_mul_left,
    sq, mul_assoc]

theorem pullAdjoint (T : Op K) : M.pull T.adjoint = (M.pull T).adjoint := by
  apply operatorDiag
  intro x
  obtain ⟨v, _, _, he⟩ := vectorNormal M x
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm _ x, he, he, Complex.conj_tsum]
  simp only [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

/-- Complete positivity tested on the support of an arbitrary finite sum. -/
theorem rankPositive {X : Type} (s : Finset X) (u : X → K.E) (v : X → H.E) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, ⟪v i, M.pull (rankOne ℂ (u i) (u j)) (v j)⟫_ℂ := by
  let e := (Fintype.equivFin ↥s).symm
  have hp : MatrixPositive (H := K) (fun i j => rankOne ℂ (u (e i)) (u (e j))) := by
    intro w
    let z := fun i => ⟪u (e i),w i⟫_ℂ
    have h : 0 ≤ conj (∑ i, z i) * (∑ i, z i) :=
      star_mul_self_nonneg _
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum, z, inner_conj_symm] at h
    rw [Finset.sum_comm] at h
    simpa only [rankOne_apply, inner_smul_right, mul_comm] using h
  have hx := M.cp _ _ hp (fun i => v (e i))
  have reindex (f : X → ℂ) : ∑ i, f (e i) = ∑ i ∈ s, f i :=
    (e.sum_comp (fun i => f i)).trans (Finset.sum_coe_sort s f)
  let g := fun i j => ⟪v i,M.pull (rankOne ℂ (u i) (u j)) (v j)⟫_ℂ
  change 0 ≤ ∑ i, ∑ j, g (e i) (e j) at hx
  simp_rw [reindex (g _)] at hx
  rwa [reindex (fun i => ∑ j ∈ s, g i j)] at hx

structure EventIndex (H K : Hilbert) where
  test : K.E
  input : H.E

def eventGram : QG.Kernel (EventIndex H K) where
  matrix p q := ⟪p.2,M.pull (rankOne ℂ p.1 q.1) q.2⟫_ℂ
  positive := by
    constructor
    · ext p q
      change conj ⟪q.2,M.pull (rankOne ℂ q.1 p.1) p.2⟫_ℂ =
        ⟪p.2,M.pull (rankOne ℂ p.1 q.1) q.2⟫_ℂ
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, ← pullAdjoint,
        adjoint_rankOne]
    intro f
    change 0 ≤ ∑ i ∈ f.support, ∑ j ∈ f.support,
      conj (f i) * ⟪i.2,M.pull (rankOne ℂ i.1 j.1) j.2⟫_ℂ * f j
    simpa only [map_smul, inner_smul_left, inner_smul_right, mul_assoc, mul_comm, mul_left_comm]
      using rankPositive M f.support EventIndex.test (fun p => f p • p.2)

theorem eventGramNorm (u : K.E) (x : H.E) : ‖(eventGram M).vector ⟨u,x⟩‖ ≤ ‖u‖ * ‖x‖ := by
  obtain ⟨v, hs, hb, he⟩ := vectorNormal M x
  have hh := (Summable.of_norm_bounded (hs.mul_left ‖rankOne ℂ u u‖)
    (fun n => diagonalBound (T := rankOne ℂ u u) le_rfl (v n))).hasSum
  have h := hh.norm_le_of_bounded (hs.hasSum.mul_left ‖rankOne ℂ u u‖)
    (fun n => diagonalBound (T := rankOne ℂ u u) le_rfl (v n))
  rw [← he, norm_rankOne] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), QG.Kernel.inner_vector, mul_pow, sq ‖u‖]
  exact (Complex.re_le_norm _).trans (h.trans (mul_le_mul_of_nonneg_left hb (by positivity)))

end QG.Witness
