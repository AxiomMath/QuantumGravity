import QG.Scalar.Laboratory.Resets.CubicGaussianMoments

/-! Cubic Wick contraction for symmetric finite arrays in standard Gaussian L². -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open QG.Boson

open private matchTriple cross from QG.Scalar.Laboratory.Resets.CubicGaussianMoments

/-- Symmetry in the adjacent slots, which generates symmetry in all three slots. -/
def CubicSymmetric {ι : Type*} (B : ι → ι → ι → ℝ) : Prop :=
  (∀ i j k, B i j k = B j i k) ∧ (∀ i j k, B i j k = B i k j)

variable {n : ℕ}

/-- The cubic with all three Gaussian contractions removed. -/
def wickCubic (B : Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, B i j k * wickCubicEntry i j k x

theorem wickCubic_measurable (B : Fin n → Fin n → Fin n → ℝ) : Measurable (wickCubic B) := by
  unfold wickCubic wickCubicEntry
  fun_prop

theorem wickCubic_memLp (B : Fin n → Fin n → Fin n → ℝ) :
    MemLp (wickCubic B) 2 (gaussLaw 0) := by
  apply memLp_finsetSum
  intro i _
  apply memLp_finsetSum
  intro j _
  apply memLp_finsetSum
  intro k _
  exact (wickCubicEntry_memLp i j k).const_mul (B i j k)

private theorem sum_matchTriple (B : Fin n → Fin n → Fin n → ℝ) (a b c : Fin n) :
    (∑ i, ∑ j, ∑ k, B i j k * matchTriple i j k a b c) = B a b c := by
  simp [matchTriple, ite_and, mul_ite]

private theorem sum_cross (B : Fin n → Fin n → Fin n → ℝ) (hs : CubicSymmetric B)
    (i j k : Fin n) :
    (∑ a, ∑ b, ∑ c, B a b c * cross i j k a b c) = 6 * B i j k := by
  simp only [cross, mul_add, Finset.sum_add_distrib, sum_matchTriple]
  have h1 := hs.2 i j k
  have h2 := hs.1 i j k
  have h3 := hs.2 j i k
  have h4 := hs.1 i k j
  have h5 := hs.1 j k i
  linarith

/-- The expectation of two cubic Wick polynomials is six times their
coefficient inner product, with one symmetric coefficient array. -/
theorem wickCubic_inner (A B : Fin n → Fin n → Fin n → ℝ) (hs : CubicSymmetric B) :
    (∫ x, wickCubic A x * wickCubic B x ∂gaussLaw 0) =
      6 * (∑ i, ∑ j, ∑ k, A i j k * B i j k) := by
  have expand (D : Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
      wickCubic D x = ∑ i, ∑ j, ∑ k, D i j k * wickCubicEntry i j k x := rfl
  have hi (i j k : Fin n) : Integrable
      (fun x => (A i j k * wickCubicEntry i j k x) * wickCubic B x) (gaussLaw 0) :=
    ((wickCubicEntry_memLp i j k).const_mul (A i j k)).integrable_mul (wickCubic_memLp B)
  have hj (i j k a b c : Fin n) : Integrable
      (fun x => (B a b c * wickCubicEntry a b c x) * wickCubicEntry i j k x) (gaussLaw 0) :=
    ((wickCubicEntry_memLp a b c).const_mul (B a b c)).integrable_mul (wickCubicEntry_memLp i j k)
  calc
    _ = ∑ i, ∑ j, ∑ k, ∫ x, (A i j k * wickCubicEntry i j k x) * wickCubic B x ∂gaussLaw 0 := by
      simp only [expand A, Finset.sum_mul]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun k _ => hi i j k)]
      simp_rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hi _ j k),
        integral_finsetSum _ (fun k _ => hi _ _ k)]
    _ = ∑ i, ∑ j, ∑ k, A i j k * (6 * B i j k) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      simp only [mul_assoc, integral_const_mul]
      congr 1
      rw [← sum_cross B hs i j k]
      simp_rw [mul_comm (wickCubicEntry i j k _), expand B, Finset.sum_mul]
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ =>
        integrable_finsetSum _ fun c _ => hj i j k a b c)]
      simp_rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun c _ => hj i j k _ b c),
        integral_finsetSum _ (fun c _ => hj i j k _ _ c), mul_assoc, integral_const_mul]
      simp_rw [mul_comm (wickCubicEntry _ _ _ _) (wickCubicEntry i j k _),
        wickCubicEntry_gram]
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem wickCubic_sq (B : Fin n → Fin n → Fin n → ℝ) (hs : CubicSymmetric B) :
    (∫ x, wickCubic B x ^ 2 ∂gaussLaw 0) = 6 * (∑ i, ∑ j, ∑ k, B i j k ^ 2) := by
  simpa only [sq] using wickCubic_inner B B hs

end QG.Scalar.Laboratory
