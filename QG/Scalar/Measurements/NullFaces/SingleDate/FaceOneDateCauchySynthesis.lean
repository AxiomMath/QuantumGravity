import QG.Scalar.Measurements.NullFaces.Operators.FaceCompactGramSynthesis

/-! Transfer uniform one-particle column errors to coherent synthesis. -/

noncomputable section

open QG.Boson QG.ScalarModel
open scoped Classical InnerProductSpace Matrix.Norms.L2Operator

namespace QG.Scalar.Laboratory

/-- The loss in passing from column errors to real coherent synthesis is
at most the number of list axes. This bound works in a weighted target norm. -/
theorem oneDate_synthesis_le_of_columns {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : EuclideanSpace ℝ ι →L[ℝ] F) {ε : ℝ} (hε : 0 ≤ ε)
    (hT : ∀ i, ‖T (EuclideanSpace.basisFun ι ℝ i)‖ ≤ ε) :
    ‖T‖ ≤ (Fintype.card ι : ℝ) * ε := by
  apply T.opNorm_le_bound (by positivity)
  intro v
  let e := EuclideanSpace.basisFun ι ℝ
  have hv : T v = ∑ i, (e.repr v i) • T (e i) := by
    conv_lhs => rw [← e.sum_repr v, map_sum]
    simp only [map_smul]
  rw [hv]
  calc
    _ ≤ ∑ i, ‖(e.repr v i) • T (e i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖v‖ * ε := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul]
      have hc : ‖e.repr v i‖ ≤ ‖v‖ :=
        (PiLp.norm_apply_le (e.repr v) i).trans_eq (e.repr.norm_map v)
      exact mul_le_mul hc (hT i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

/-- The canonical mixed Gram error follows from column comparisons on the
same real axes. The two coherent synthesis norms use the ordinary one-body
Hilbert norm of the fixed frame. -/
theorem oneDate_compactGram_le_of_columns {ι : Type} [Fintype ι]
    (q p : ι → Amp) (hq : ∀ i, Amplitude (q i)) (hp : ∀ i, Amplitude (p i))
    (Q P Q₀ P₀ : EuclideanSpace ℝ ι →L[ℝ] CompactRealFrame)
    (hQ : ∀ i, Q (EuclideanSpace.basisFun ι ℝ i) = compactRealRead ((2 * Complex.I) • ampLp (q i)))
    (hP : ∀ i, P (EuclideanSpace.basisFun ι ℝ i) = compactRealRead (ampLp (p i)))
    (hCanonical : Q₀.adjoint.comp P₀ = 1) {εq εp : ℝ} (hεq : 0 ≤ εq) (hεp : 0 ≤ εp)
    (hFirst : ∀ i, ‖(Q - Q₀) (EuclideanSpace.basisFun ι ℝ i)‖ ≤ εq)
    (hSecond : ∀ i, ‖(P - P₀) (EuclideanSpace.basisFun ι ℝ i)‖ ≤ εp) :
    ‖workingGram q p - 1‖ ≤ (Fintype.card ι : ℝ) * (εq * ‖P‖ + ‖Q₀‖ * εp) := by
  refine (compactGram_le_of_synthesis q p hq hp Q P Q₀ P₀ hQ hP hCanonical).trans ?_
  calc
    _ ≤ ((Fintype.card ι : ℝ) * εq) * ‖P‖ + ‖Q₀‖ * ((Fintype.card ι : ℝ) * εp) :=
      add_le_add (mul_le_mul_of_nonneg_right (oneDate_synthesis_le_of_columns _ hεq hFirst) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (oneDate_synthesis_le_of_columns _ hεp hSecond) (norm_nonneg _))
    _ = _ := by ring

end QG.Scalar.Laboratory
