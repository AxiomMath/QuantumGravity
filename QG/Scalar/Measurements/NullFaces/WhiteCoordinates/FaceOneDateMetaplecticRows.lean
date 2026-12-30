import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateMetaplecticFrame
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticFrameCoordinates
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickMarkedRows

/-! Physical Weyl quadratures on their joint finite phase chart. -/

noncomputable section

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open QG.ScalarModel QG.Boson

namespace QG.Scalar.Laboratory

local instance : InnerProductSpace ℝ RealFrameAmbient := InnerProductSpace.complexToReal

open QG.Scalar.Geometry.PriorGaussian
open QG.Scalar.Evaporation.TerminalQuadraticFrameCoordinates

/-- Doubling the configuration column converts the original convention
with mixed pairing one half to the ordered position-momentum form. -/
def faceOneDate_phaseRows {ι : Type*} (q p : ι → Amp) : ι ⊕ ι → Amp :=
  Sum.elim (fun i => (2 : ℂ) • q i) p

theorem faceOneDate_phaseRows_valid {ι : Type} [Fintype ι] {q p : ι → Amp}
    (h : Shift q p) (j : ι ⊕ ι) : Amplitude (faceOneDate_phaseRows q p j) := by
  cases j with
  | inl i => exact amplitude_smul _ (h.1 i).1
  | inr i => exact (h.1 i).2

theorem faceOneDate_phaseRows_pair {ι : Type} [Fintype ι] {q p : ι → Amp}
    (h : Shift q p) (i j : ι ⊕ ι) :
    (pairAmp (faceOneDate_phaseRows q p i) (faceOneDate_phaseRows q p j)).im =
      positionMomentumJ i j := by
  have hTwice (z : ℂ) : ((2 : ℂ) * z).im = 2 * z.im := by
    rw [Complex.mul_im]
    norm_num
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [faceOneDate_phaseRows, Sum.elim_inl, pair_smul_left, pair_smul_right,
        map_ofNat, hTwice, (h.2 i j).1, mul_zero, positionMomentumJ, fromBlocks_apply₁₁,
        Matrix.zero_apply]
    | inr j =>
      simpa only [faceOneDate_phaseRows, Sum.elim_inl, Sum.elim_inr, pair_smul_left,
        map_ofNat, hTwice, positionMomentumJ, fromBlocks_apply₁₂, one_apply] using (h.2 i j).2.2
  | inr i =>
    cases j with
    | inl j =>
      rw [← pair_conj (faceOneDate_phaseRows q p (.inl j)) (faceOneDate_phaseRows q p (.inr i)),
        Complex.conj_im]
      simp only [faceOneDate_phaseRows, Sum.elim_inl, Sum.elim_inr, pair_smul_left, map_ofNat,
        hTwice, (h.2 j i).2.2, positionMomentumJ, fromBlocks_apply₂₁, Matrix.neg_apply, one_apply,
        eq_comm]
    | inr j => exact (h.2 i j).2.1

/-- The skew matrix on the supplied marks and spares in their coefficient space. -/
def faceOneDate_phaseUnit (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι))ˣ where
  val := Matrix.toEuclideanCLM (𝕜 := ℝ) positionMomentumJ
  inv := Matrix.toEuclideanCLM (𝕜 := ℝ) (-positionMomentumJ)
  val_inv := by rw [← map_mul, mul_neg, positionMomentumJ_square, neg_neg, map_one]
  inv_val := by rw [← map_mul, neg_mul, positionMomentumJ_square, neg_neg, map_one]

theorem faceOneDate_phaseUnit_bounds (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ‖(↑(faceOneDate_phaseUnit ι) : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι))‖ ≤ 1 ∧
    ‖(↑(faceOneDate_phaseUnit ι)⁻¹ : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι))‖ ≤ 1 := by
  have hVal : ‖(↑(faceOneDate_phaseUnit ι) :
      EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι))‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hAct : (((faceOneDate_phaseUnit ι : (EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ]
        EuclideanSpace ℝ (ι ⊕ ι))ˣ) : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ]
        EuclideanSpace ℝ (ι ⊕ ι)) u).ofLp =
        Sum.elim (fun i => u (.inr i)) (fun i => -u (.inl i)) := by
      change Matrix.mulVec positionMomentumJ u.ofLp = _
      rw [show u.ofLp = Sum.elim (fun i => u (.inl i)) (fun i => u (.inr i))
        from (Sum.elim_comp_inl_inr u.ofLp).symm]
      simp only [positionMomentumJ, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
        Matrix.neg_mulVec, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr]
      rfl
    simp only [Fintype.sum_sum_type, hAct, Sum.elim_inl, Sum.elim_inr, Even.neg_pow (by decide : Even 2)]
    exact le_of_eq (add_comm _ _)
  refine ⟨hVal, ?_⟩
  change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (-(positionMomentumJ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))‖ ≤ 1
  rw [map_neg, norm_neg]
  exact hVal

/-- The exact skew pairing persists under synthesis of all the supplied
real coefficients. -/
theorem faceOneDate_phaseRows_form {ι : Type} [Fintype ι] {q p : ι → Amp}
    (h : Shift q p) (a b : EuclideanSpace ℝ (ι ⊕ ι)) :
    (⟪amplitudeOperator (faceOneDate_phaseRows q p) a,
      amplitudeOperator (faceOneDate_phaseRows q p) b⟫_ℂ).im =
      ⟪a, ((faceOneDate_phaseUnit ι : (EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ]
        EuclideanSpace ℝ (ι ⊕ ι))ˣ) : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ]
        EuclideanSpace ℝ (ι ⊕ ι)) b⟫_ℝ := by
  change (⟪∑ i, a i • ampLp (faceOneDate_phaseRows q p i),
    ∑ j, b j • ampLp (faceOneDate_phaseRows q p j)⟫_ℂ).im = _
  have hScalar (u v : ℝ) (z : ℂ) :
      (RCLike.ofReal v * (star (RCLike.ofReal u) * z)).im = v * (u * z.im) := by
    change ((v : ℂ) * (conj (u : ℂ) * z)).im = _
    rw [Complex.conj_ofReal, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
  simp only [sum_inner, inner_sum, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
    inner_smul_right, Finset.mul_sum, Complex.im_sum, starRingEnd_apply, hScalar,
    ampLp_inner (faceOneDate_phaseRows_valid h _) (faceOneDate_phaseRows_valid h _),
    faceOneDate_phaseRows_pair h]
  change (∑ j, ∑ i, b j * (a i * positionMomentumJ i j)) =
    ⟪a, Matrix.toEuclideanCLM (𝕜 := ℝ) positionMomentumJ b⟫_ℝ
  rw [Finset.sum_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toEuclideanCLM]
  simp only [dotProduct, mulVec, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The initial two normalized real slot lists form an orthonormal real
family in physical amplitude L². -/
theorem faceOneDate_referenceRows_orthonormal {ι : Type} [Fintype ι] (f : ι → Amp)
    (hf : ∀ i, Amplitude (f i))
    (hOrtho : ∀ i j, pairAmp (f i) (f j) = if i = j then 1 else 0) :
    let q i := (1 / 2 : ℂ) • undoScalar (f i)
    let p i := Complex.I • undoScalar (f i)
    Shift q p ∧ Orthonormal ℝ (fun i => ampLp (faceOneDate_phaseRows q p i)) := by
  intro q p
  have hq (i : ι) : Amplitude (q i) := amplitude_smul _ (undo_valid (hf i))
  have hp (i : ι) : Amplitude (p i) := amplitude_smul _ (undo_valid (hf i))
  have hq2 (i : ι) : (2 : ℂ) • q i = undoScalar (f i) := by
    dsimp only [q]
    rw [smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]
  have hs : Shift q p := by
    refine ⟨fun i => ⟨hq i, hp i⟩, fun i j => ?_⟩
    dsimp only [q, p]
    simp only [pair_smul_left, pair_smul_right, undo_pair, hOrtho]
    split <;> norm_num [Complex.div_im, Complex.mul_im]
  refine ⟨hs, ?_⟩
  rw [orthonormal_iff_ite]
  intro i j
  rw [real_inner_eq_re_inner ℂ, RCLike.re_to_complex,
    ampLp_inner (faceOneDate_phaseRows_valid hs _) (faceOneDate_phaseRows_valid hs _)]
  cases i <;> cases j <;>
    simp only [faceOneDate_phaseRows, Sum.elim_inl, Sum.elim_inr, hq2, p,
      pair_smul_left, pair_smul_right, undo_pair, hOrtho, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, ite_false] <;> split <;> norm_num [Complex.mul_re]

theorem faceOneDate_phaseRows_opNorm_le {ι : Type*} [Fintype ι] (r : ι → Amp)
    (h : Orthonormal ℝ (fun i => ampLp (r i))) : ‖amplitudeOperator r‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
  change ‖∑ i, a i • ampLp (r i)‖ ≤ 1 * ‖a‖
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.real_norm_sq_eq]
  have hScalar (u v : ℝ) (z : ℂ) :
      (RCLike.ofReal v * (star (RCLike.ofReal u) * z)).re = v * (u * z.re) := by
    change ((v : ℂ) * (conj (u : ℂ) * z)).re = _
    rw [Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hGram (i j : ι) : (⟪ampLp (r i), ampLp (r j)⟫_ℂ).re = if i = j then 1 else 0 := by
    simpa only [real_inner_eq_re_inner ℂ, RCLike.re_to_complex] using (orthonormal_iff_ite.mp h) i j
  simp only [RCLike.re_to_complex, sum_inner, inner_sum, RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_left, inner_smul_right, Finset.mul_sum, Complex.re_sum, starRingEnd_apply,
    hScalar, hGram, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq', pow_two, le_refl]

/-- A uniform physical error on each signed row bounds the simultaneous
synthesis operator, with a polynomial cardinality cost. -/
theorem faceOneDate_phaseRows_omission {ι : Type*} [Fintype ι] (r : ι → Amp)
    {e : ℝ} (he : 0 ≤ e) (hr : ∀ j, ‖ampLp (r j)‖ ≤ e) :
    ‖amplitudeOperator r‖ ≤ (Fintype.card ι : ℝ) * e := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  change ‖∑ i, a i • ampLp (r i)‖ ≤ _
  calc
    _ ≤ ∑ j, ‖a j • ampLp (r j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : ι, e * ‖a‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, mul_comm]
      exact mul_le_mul (hr j) (PiLp.norm_apply_le a j) (norm_nonneg _) he
    _ = _ := by simp [mul_assoc]

end QG.Scalar.Laboratory
