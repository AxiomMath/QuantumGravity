import QG.Scalar.Measurements.NullFaces.Operators.FaceCompactGramCorrection
import QG.Boson.AmpSpace

/-! Coherent column estimates for the finite compact symplectic correction. -/

noncomputable section

open ContinuousLinearMap QG.Boson QG.ScalarModel
open scoped Classical InnerProductSpace Matrix.Norms.L2Operator

namespace QG.Scalar.Laboratory

variable {ι : Type} [Fintype ι]

/-- The complex one-body space considered as a real Hilbert space for
the mixed symplectic read. -/
def CompactRealFrame := RealFrameAmbient

instance : NormedAddCommGroup CompactRealFrame := inferInstanceAs (NormedAddCommGroup RealFrameAmbient)
instance : CompleteSpace CompactRealFrame := inferInstanceAs (CompleteSpace RealFrameAmbient)
instance : InnerProductSpace ℝ CompactRealFrame :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ RealFrameAmbient)

/-- View a complex one-body vector in the real coefficient estimate. -/
def compactRealRead (v : RealFrameAmbient) : CompactRealFrame := v

private abbrev gramOperator :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)

private theorem compactGram_operator (q p : ι → Amp)
    (hq : ∀ i, Amplitude (q i)) (hp : ∀ i, Amplitude (p i))
    (Q P : EuclideanSpace ℝ ι →L[ℝ] CompactRealFrame)
    (hQ : ∀ i, Q (EuclideanSpace.basisFun ι ℝ i) = compactRealRead ((2 * Complex.I) • ampLp (q i)))
    (hP : ∀ i, P (EuclideanSpace.basisFun ι ℝ i) = compactRealRead (ampLp (p i))) :
    gramOperator (workingGram q p) = Q.adjoint.comp P := by
  let e := EuclideanSpace.basisFun ι ℝ
  let M := (gramOperator (ι := ι)).symm (Q.adjoint.comp P)
  have hEntry (G : Matrix ι ι ℝ) (i j : ι) : ⟪e i, gramOperator G (e j)⟫_ℝ = G i j := by
    rw [Matrix.inner_toEuclideanCLM]
    simp [e, EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct]
  have hM : gramOperator M = Q.adjoint.comp P := (gramOperator (ι := ι)).apply_symm_apply _
  suffices workingGram q p = M by rw [this, hM]
  apply Matrix.ext
  intro i j
  calc
    workingGram q p i j = ⟪Q (e i), P (e j)⟫_ℝ := by
      dsimp only [e]
      rw [hQ, hP]
      change 2 * (pairAmp (q i) (p j)).im =
        (⟪(2 * Complex.I) • ampLp (q i), ampLp (p j)⟫_ℂ).re
      rw [inner_smul_left, ampLp_inner (hq i) (hp j)]
      simp [Complex.mul_re, Complex.mul_im]
    _ = ⟪e i, Q.adjoint (P (e j))⟫_ℝ := (adjoint_inner_right Q (e i) (P (e j))).symm
    _ = M i j := by rw [← hEntry M i j, hM]; rfl

private theorem mixedAdjoint_bound {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (Q P Q₀ P₀ : E →L[ℝ] F) :
    ‖Q.adjoint.comp P - Q₀.adjoint.comp P₀‖ ≤
      ‖Q - Q₀‖ * ‖P‖ + ‖Q₀‖ * ‖P - P₀‖ := by
  let adj := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := F)
  have he : Q.adjoint.comp P - Q₀.adjoint.comp P₀ =
      (Q - Q₀).adjoint.comp P + Q₀.adjoint.comp (P - P₀) := by
    change _ = (adj (Q - Q₀)).comp P + _
    rw [adj.map_sub, sub_comp, comp_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc
      _ ≤ ‖adj (Q - Q₀)‖ * ‖P‖ := (adj (Q - Q₀)).opNorm_comp_le P
      _ = _ := by rw [adj.norm_map]
  · calc
      _ ≤ ‖adj Q₀‖ * ‖P - P₀‖ := (adj Q₀).opNorm_comp_le (P - P₀)
      _ = _ := by rw [adj.norm_map]

/-- The mixed Gram is close to identity when both compact synthesis
maps approximate a canonical pair on the whole coefficient space. -/
theorem compactGram_le_of_synthesis (q p : ι → Amp)
    (hq : ∀ i, Amplitude (q i)) (hp : ∀ i, Amplitude (p i))
    (Q P Q₀ P₀ : EuclideanSpace ℝ ι →L[ℝ] CompactRealFrame)
    (hQ : ∀ i, Q (EuclideanSpace.basisFun ι ℝ i) = compactRealRead ((2 * Complex.I) • ampLp (q i)))
    (hP : ∀ i, P (EuclideanSpace.basisFun ι ℝ i) = compactRealRead (ampLp (p i)))
    (hCanonical : Q₀.adjoint.comp P₀ = 1) :
    ‖workingGram q p - 1‖ ≤ ‖Q - Q₀‖ * ‖P‖ + ‖Q₀‖ * ‖P - P₀‖ := by
  have hOp := compactGram_operator q p hq hp Q P hQ hP
  calc
    ‖workingGram q p - 1‖ = ‖gramOperator (ι := ι) (workingGram q p - 1)‖ := rfl
    _ = ‖Q.adjoint.comp P - Q₀.adjoint.comp P₀‖ := by
      congr 1
      exact ((gramOperator (ι := ι)).map_sub _ _).trans
        (congrArg₂ (· - ·) hOp (((gramOperator (ι := ι)).map_one).trans hCanonical.symm))
    _ ≤ _ := mixedAdjoint_bound Q P Q₀ P₀

/-- The exact inverse acts on any momentum synthesis by precomposition.
Operator-norm bounds transfer to all coherent coefficients in the same
target norm, including a weighted graph norm. -/
theorem compactGram_correctSynthesis {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Matrix ι ι ℝ) (hG : ‖G - 1‖ ≤ 1/2) (P : EuclideanSpace ℝ ι →L[ℝ] E) :
    let T := P.comp (gramOperator G⁻¹)
    (∀ j, T (EuclideanSpace.basisFun ι ℝ j) = ∑ i,
      G⁻¹ i j • P (EuclideanSpace.basisFun ι ℝ i)) ∧
      ‖T - P‖ ≤ 2 * ‖P‖ * ‖G - 1‖ := by
  dsimp only
  constructor
  · intro j
    let e := EuclideanSpace.basisFun ι ℝ
    have he : gramOperator G⁻¹ (e j) = ∑ i, G⁻¹ i j • e i := by
      nth_rw 1 [← e.sum_repr (gramOperator G⁻¹ (e j))]
      congr 1
      ext i
      simp [e, EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct]
    change P (gramOperator G⁻¹ (e j)) = _
    rw [he, map_sum]
    simp only [map_smul, e]
  · have he : P.comp (gramOperator G⁻¹) - P = P.comp (gramOperator (G⁻¹ - 1)) := by
      rw [map_sub, map_one, comp_sub]
      rfl
    rw [he]
    calc
      _ ≤ ‖P‖ * ‖G⁻¹ - 1‖ := by
        simpa only [Matrix.cstar_norm_def] using P.opNorm_comp_le (gramOperator (G⁻¹ - 1))
      _ ≤ ‖P‖ * (2 * ‖G - 1‖) :=
        mul_le_mul_of_nonneg_left (compactGram_inverse_bound G hG).2 (norm_nonneg _)
      _ = _ := by ring

end QG.Scalar.Laboratory
