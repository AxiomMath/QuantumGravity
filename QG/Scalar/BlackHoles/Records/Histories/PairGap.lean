import QG.Scalar.BlackHoles.Records.Histories.MixerPair
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Fin.Basic

/-! Compression of the two-copy Fourier tensor to its straight and swapped coordinates. -/

noncomputable section
open scoped Classical ComplexConjugate Kronecker Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven

abbrev FourierPairIndex (n : ℕ) := Fin n × Fin n
abbrev FourierMomentIndex (n : ℕ) := FourierPairIndex n × FourierPairIndex n

/-- The Fourier tensor on two ordinary and two conjugate coordinates. -/
def fourierTensor (n : ℕ) : Matrix (FourierMomentIndex n) (FourierMomentIndex n) ℂ :=
  let F := Matrix.of (Driven.fourier n)
  (F ⊗ₖ F) ⊗ₖ (F ⊗ₖ F).map (starRingEnd ℂ)

/-- Projection onto straight and swapped ordered coordinates. -/
def unorderedPairProjection (n : ℕ) : Matrix (FourierMomentIndex n) (FourierMomentIndex n) ℂ :=
  Matrix.diagonal fun j => if j.1 = j.2 ∨ j.1 = j.2.swap then 1 else 0

theorem fourierPairKernel_eq_tensor_mul_projection (n : ℕ) :
    fourierPairKernel n = fourierTensor n * unorderedPairProjection n := by
  funext i j
  rw [unorderedPairProjection, Matrix.mul_diagonal]
  change (if (j.1.1 = j.2.1 ∧ j.1.2 = j.2.2) ∨ (j.1.1 = j.2.2 ∧ j.1.2 = j.2.1) then
    fourierTensor n i j else 0) = _
  simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap, mul_ite, mul_one, mul_zero]

private theorem cis_add_gap (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem cis_sub_gap (a b : ℝ) : cis a * conj (cis b) = cis (a - b) := by
  rw [cis, cis, cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem cis_add_period_gap (x : ℝ) (k : ℤ) :
    cis (x + 2 * Real.pi * (k : ℝ)) = cis x := by
  rw [cis_add_gap, cis]
  have hperiod : cis (2 * Real.pi * (k : ℝ)) = 1 := by
    unfold cis
    convert Complex.exp_int_mul_two_pi_mul_I k using 2
    push_cast
    ring
  rw [hperiod, mul_one]

private def inverseRoot (n : ℕ) : ℂ := ((Real.sqrt n : ℝ) : ℂ)⁻¹

private theorem conj_inverseRoot (n : ℕ) : conj (inverseRoot n) = inverseRoot n := by
  rw [inverseRoot, map_inv₀, Complex.conj_ofReal]

private def differenceIndex {n : ℕ} (p : FourierPairIndex n) : Fin n := (p.1 - p.2).rev

private def differenceIndexEquiv {n : ℕ} [NeZero n] (b : Fin n) : Fin n ≃ Fin n where
  toFun a := differenceIndex (a, b)
  invFun d := d.rev + b
  left_inv a := by simp [differenceIndex]
  right_inv d := by simp [differenceIndex]

private def differenceEmbedding (n : ℕ) : Matrix (FourierPairIndex n) (Fin n) ℂ :=
  fun p d => if differenceIndex p = d then inverseRoot n else 0

private theorem inverseRoot_sq {n : ℕ} : inverseRoot n ^ 2 = (n : ℂ)⁻¹ := by
  rw [inverseRoot, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    Complex.ofReal_natCast]

private theorem differenceEmbedding_isometry {n : ℕ} [NeZero n] :
    (differenceEmbedding n)ᴴ * differenceEmbedding n = 1 := by
  funext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  have hsum (b : Fin n) :
      (∑ a : Fin n, (differenceEmbedding n)ᴴ i (a, b) * differenceEmbedding n (a, b) j) =
        if i = j then inverseRoot n ^ 2 else 0 := by
    rw [← Equiv.sum_comp (differenceIndexEquiv b).symm
      (fun a => (differenceEmbedding n)ᴴ i (a, b) * differenceEmbedding n (a, b) j)]
    have hidx (a : Fin n) : differenceIndex ((differenceIndexEquiv b).symm a, b) = a :=
      (differenceIndexEquiv b).apply_symm_apply a
    simp only [Matrix.conjTranspose_apply, differenceEmbedding, hidx, Complex.star_def]
    by_cases hij : i = j <;> simp [apply_ite, conj_inverseRoot, ite_mul, eq_comm, pow_two, hij]
  simp_rw [hsum]
  by_cases hij : i = j
  · subst j
    simp [inverseRoot_sq, nsmul_eq_mul, NeZero.ne n]
  · simp [hij]

private theorem norm_of_conjTranspose_mul_self_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] [DecidableEq κ] (A : Matrix ι κ ℂ) (h : Aᴴ * A = 1) : ‖A‖ = 1 := by
  have hsq : ‖A‖ * ‖A‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, h, norm_one]
  nlinarith only [hsq, norm_nonneg A, sq_nonneg (‖A‖ - 1)]

private def fourierDifferenceBlock (n : ℕ) : Matrix (FourierPairIndex n) (FourierPairIndex n) ℂ :=
  inverseRoot n • (differenceEmbedding n * Matrix.of (Driven.fourier n) * (differenceEmbedding n)ᴴ)

private theorem fourierDifferenceBlock_entry {n : ℕ} (p q : FourierPairIndex n) :
    fourierDifferenceBlock n p q = inverseRoot n ^ 3 *
      Driven.fourier n (differenceIndex p) (differenceIndex q) := by
  have hmul (r : Fin n) :
      (differenceEmbedding n * Matrix.of (Driven.fourier n)) p r =
        inverseRoot n * Driven.fourier n (differenceIndex p) r := by
    simp [Matrix.mul_apply, differenceEmbedding, ite_mul, eq_comm]
  rw [fourierDifferenceBlock, Matrix.smul_apply, Matrix.mul_apply]
  simp only [hmul, Matrix.conjTranspose_apply, differenceEmbedding, Complex.star_def]
  have hconj (r : Fin n) :
      conj (ite (differenceIndex q = r) (inverseRoot n) 0) =
        ite (differenceIndex q = r) (inverseRoot n) 0 := by
    split <;> simp [conj_inverseRoot]
  simp only [hconj, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_eq_mul]
  ring

private theorem fourierDifferenceBlock_norm_le {n : ℕ} [NeZero n] :
    ‖fourierDifferenceBlock n‖ ≤ (Real.sqrt n)⁻¹ := by
  have hE : ‖differenceEmbedding n‖ = 1 :=
    norm_of_conjTranspose_mul_self_eq_one _ differenceEmbedding_isometry
  have hF : ‖Matrix.of (Driven.fourier n)‖ = 1 := by
    apply norm_of_conjTranspose_mul_self_eq_one
    exact (Matrix.mem_unitaryGroup_iff'.mp (fourier_unitary n))
  rw [fourierDifferenceBlock, norm_smul]
  have hweight : ‖inverseRoot n‖ = (Real.sqrt n)⁻¹ := by
    rw [inverseRoot, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [hweight]
  have hproduct := Matrix.l2_opNorm_mul
    (differenceEmbedding n * Matrix.of (Driven.fourier n)) (differenceEmbedding n)ᴴ
  rw [Matrix.l2_opNorm_conjTranspose, hE, mul_one] at hproduct
  have hleft := Matrix.l2_opNorm_mul (differenceEmbedding n) (Matrix.of (Driven.fourier n))
  rw [hE, hF, mul_one] at hleft
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (hproduct.trans hleft) (inv_nonneg.mpr (Real.sqrt_nonneg _))

private def fourierPhase {n : ℕ} (a b : Fin n) : ℝ :=
  2 * Real.pi * ((a.val : ℝ) + 1) * ((b.val : ℝ) + 1) / n

private theorem fourier_eq_phase {n : ℕ} (a b : Fin n) :
    Driven.fourier n a b = inverseRoot n * cis (fourierPhase a b) := by
  rw [Driven.fourier, inverseRoot, fourierPhase, div_eq_mul_inv, mul_comm]

private def differencePhase {n : ℕ} (p q : FourierPairIndex n) : ℝ :=
  2 * Real.pi * (((p.1.val : ℝ) - p.2.val) * ((q.1.val : ℝ) - q.2.val)) / n

private def wrapCoeff {n : ℕ} (p : FourierPairIndex n) : ℤ :=
  if p.2 ≤ p.1 then 1 else 0

private theorem differenceIndex_int {n : ℕ} (p : FourierPairIndex n) :
    ((differenceIndex p).val : ℤ) + 1 = (n : ℤ) * wrapCoeff p - ((p.1.val : ℤ) - p.2.val) := by
  have hrev : (((p.1 - p.2).rev).val : ℤ) + 1 = (n : ℤ) - ((p.1 - p.2).val : ℤ) := by
    simp only [Fin.val_rev]
    omega
  rw [differenceIndex, hrev, Fin.intCast_val_sub_eq_sub_add_ite, wrapCoeff]
  split_ifs <;> ring

private theorem fourierPhase_differenceIndex {n : ℕ} [NeZero n] (p q : FourierPairIndex n) :
    cis (fourierPhase (differenceIndex p) (differenceIndex q)) = cis (differencePhase p q) := by
  let x : ℤ := (p.1.val : ℤ) - p.2.val
  let y : ℤ := (q.1.val : ℤ) - q.2.val
  let k : ℤ := (n : ℤ) * wrapCoeff p * wrapCoeff q - wrapCoeff p * y - wrapCoeff q * x
  have hcast (r : FourierPairIndex n) :
      ((differenceIndex r).val : ℝ) + 1 =
        (n : ℝ) * (wrapCoeff r : ℝ) - ((r.1.val : ℝ) - r.2.val) := by
    exact_mod_cast differenceIndex_int r
  have harg : fourierPhase (differenceIndex p) (differenceIndex q) =
      differencePhase p q + 2 * Real.pi * (k : ℝ) := by
    rw [fourierPhase, hcast, hcast, differencePhase]
    dsimp only [k, x, y]
    push_cast
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp
    ring
  rw [harg, cis_add_period_gap]

private theorem fourierTensor_phase {n : ℕ} (i j : FourierMomentIndex n) :
    fourierTensor n i j = inverseRoot n ^ 4 *
      cis (fourierPhase i.1.1 j.1.1 + fourierPhase i.1.2 j.1.2 -
        (fourierPhase i.2.1 j.2.1 + fourierPhase i.2.2 j.2.2)) := by
  change Driven.fourier n i.1.1 j.1.1 * Driven.fourier n i.1.2 j.1.2 *
    conj (Driven.fourier n i.2.1 j.2.1 * Driven.fourier n i.2.2 j.2.2) = _
  simp only [fourier_eq_phase, map_mul, conj_inverseRoot]
  rw [← cis_sub_gap, cis_add_gap, cis_add_gap, map_mul]
  ring

/-- Both straight-to-straight and swapped-to-swapped blocks have constant
entries. The normalization is the fourth power of `1 / sqrt n`. -/
theorem fourierTensor_same_orientation {n : ℕ} (p q : FourierPairIndex n) :
    fourierTensor n (p, p) (q, q) = (n : ℂ)⁻¹ ^ 2 ∧
      fourierTensor n (p, p.swap) (q, q.swap) = (n : ℂ)⁻¹ ^ 2 := by
  have hweight : inverseRoot n ^ 4 = (n : ℂ)⁻¹ ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, inverseRoot_sq]
  constructor
  · rw [fourierTensor_phase, hweight]
    simp [cis]
  · rw [fourierTensor_phase, hweight]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [add_comm (fourierPhase p.2 q.2), sub_self]
    simp [cis]

private theorem fourierTensor_mixed_orientation {n : ℕ} [NeZero n] (p q : FourierPairIndex n) :
    fourierTensor n (p, p) (q, q.swap) = fourierDifferenceBlock n p q ∧
      fourierTensor n (p, p.swap) (q, q) = fourierDifferenceBlock n p q := by
  have hblock : fourierDifferenceBlock n p q = inverseRoot n ^ 4 * cis (differencePhase p q) := by
    rw [fourierDifferenceBlock_entry, fourier_eq_phase, fourierPhase_differenceIndex]
    ring
  have hphase : fourierPhase p.1 q.1 + fourierPhase p.2 q.2 -
      (fourierPhase p.1 q.2 + fourierPhase p.2 q.1) = differencePhase p q := by
    unfold fourierPhase differencePhase
    ring
  constructor
  · rw [hblock, fourierTensor_phase]
    simp only [Prod.fst_swap, Prod.snd_swap, hphase]
  · rw [hblock, fourierTensor_phase]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [add_comm (fourierPhase p.2 q.1), hphase]

/-- The two mixed-orientation blocks factor through the Fourier transform of
the modular coordinate difference. Both `ℓ² → ℓ²` operator norms are at most
`1 / sqrt n` before restricting the swapped coordinates to distinct pairs. -/
theorem fourierTensor_mixed_orientation_norm_le {n : ℕ} [NeZero n] :
    ‖Matrix.of (fun p q : FourierPairIndex n => fourierTensor n (p, p) (q, q.swap))‖ ≤
        (Real.sqrt n)⁻¹ ∧
      ‖Matrix.of (fun p q : FourierPairIndex n => fourierTensor n (p, p.swap) (q, q))‖ ≤
        (Real.sqrt n)⁻¹ := by
  constructor
  · rw [show Matrix.of (fun p q : FourierPairIndex n => fourierTensor n (p, p) (q, q.swap)) =
      fourierDifferenceBlock n from
      funext fun p => funext fun q => (fourierTensor_mixed_orientation p q).1]
    exact fourierDifferenceBlock_norm_le (n := n)
  · rw [show Matrix.of (fun p q : FourierPairIndex n => fourierTensor n (p, p.swap) (q, q)) =
      fourierDifferenceBlock n from
      funext fun p => funext fun q => (fourierTensor_mixed_orientation p q).2]
    exact fourierDifferenceBlock_norm_le (n := n)

private def pairFourier (n : ℕ) : Matrix (FourierPairIndex n) (FourierPairIndex n) ℂ :=
  Matrix.of (Driven.fourier n) ⊗ₖ Matrix.of (Driven.fourier n)

private theorem pairFourier_unitary (n : ℕ) : pairFourier n ∈ Matrix.unitaryGroup _ ℂ := by
  have hF : Matrix.of (Driven.fourier n) * (Matrix.of (Driven.fourier n))ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (fourier_unitary n)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pairFourier,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hF, Matrix.one_kronecker_one]

private theorem fourierTensor_unitary (n : ℕ) : fourierTensor n ∈ Matrix.unitaryGroup _ ℂ := by
  have hG : pairFourier n * (pairFourier n)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (pairFourier_unitary n)
  have hGc : (pairFourier n).map (starRingEnd ℂ) * ((pairFourier n).map (starRingEnd ℂ))ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.map_star_mem_unitaryGroup_iff.mpr (pairFourier_unitary n))
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  change (pairFourier n ⊗ₖ (pairFourier n).map (starRingEnd ℂ)) *
    (pairFourier n ⊗ₖ (pairFourier n).map (starRingEnd ℂ))ᴴ = 1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hG, hGc,
    Matrix.one_kronecker_one]

/-- The vectorization of the identity on the two ordinary copies. -/
def haarIdentityVector (n : ℕ) : EuclideanSpace ℂ (FourierMomentIndex n) :=
  WithLp.toLp 2 fun i => if i.2 = i.1 then 1 else 0

/-- The vectorization of the swap on the two ordinary copies. -/
def haarSwapVector (n : ℕ) : EuclideanSpace ℂ (FourierMomentIndex n) :=
  WithLp.toLp 2 fun i => if i.2 = i.1.swap then 1 else 0

/-- The span of the two contraction invariants of the Haar two-copy moment. -/
def haarPairInvariant (n : ℕ) : Submodule ℂ (EuclideanSpace ℂ (FourierMomentIndex n)) :=
  Submodule.span ℂ {haarIdentityVector n, haarSwapVector n}

/-- The orthogonal projection onto the identity and swap vectors, in the
matrix basis where the Euclidean norm is the Hilbert–Schmidt norm. -/
def haarPairProjection (n : ℕ) : Matrix (FourierMomentIndex n) (FourierMomentIndex n) ℂ :=
  (Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)).symm
    (haarPairInvariant n).starProjection

private theorem pairFourier_rows {n : ℕ} (p q : FourierPairIndex n) :
    (∑ r, pairFourier n p r * conj (pairFourier n q r)) = if q = p then 1 else 0 := by
  have h := Matrix.mem_unitaryGroup_iff.mp (pairFourier_unitary n)
  simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, Complex.star_def, eq_comm] using
    congrArg (fun (A : Matrix (FourierPairIndex n) (FourierPairIndex n) ℂ) => A p q) h

private theorem pairFourier_swap_right {n : ℕ} (p q : FourierPairIndex n) :
    pairFourier n p q.swap = pairFourier n p.swap q := by
  change Driven.fourier n p.1 q.2 * Driven.fourier n p.2 q.1 =
    Driven.fourier n p.2 q.1 * Driven.fourier n p.1 q.2
  exact mul_comm _ _

private theorem tensor_mulVec_pairIndicator {n : ℕ} (i : FourierMomentIndex n)
    (g : FourierPairIndex n → FourierPairIndex n) :
    (fourierTensor n *ᵥ fun j => if j.2 = g j.1 then 1 else 0) i =
      ∑ p, pairFourier n i.1 p * conj (pairFourier n i.2 (g p)) := by
  change (∑ j : FourierMomentIndex n, (pairFourier n i.1 j.1 * conj (pairFourier n i.2 j.2)) *
    (if j.2 = g j.1 then 1 else 0)) = _
  simp [Fintype.sum_prod_type, mul_ite]

/-- The Fourier tensor preserves both of the vectors in the Haar invariant span. -/
theorem fourierTensor_fixed_vectors (n : ℕ) :
    Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)
        (fourierTensor n) (haarIdentityVector n) = haarIdentityVector n ∧
      Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)
        (fourierTensor n) (haarSwapVector n) = haarSwapVector n := by
  constructor
  · ext i
    change (fourierTensor n *ᵥ fun j => if j.2 = j.1 then 1 else 0) i = _
    calc
      _ = ∑ p, pairFourier n i.1 p * conj (pairFourier n i.2 p) :=
        tensor_mulVec_pairIndicator i id
      _ = _ := pairFourier_rows i.1 i.2
  · ext i
    change (fourierTensor n *ᵥ fun j => if j.2 = j.1.swap then 1 else 0) i = _
    rw [tensor_mulVec_pairIndicator (g := Prod.swap)]
    simp only [pairFourier_swap_right, pairFourier_rows]
    change (if i.2.swap = i.1 then 1 else 0 : ℂ) = if i.2 = i.1.swap then 1 else 0
    have h : i.2.swap = i.1 ↔ i.2 = i.1.swap := by
      constructor <;> intro he <;> simpa using congrArg Prod.swap he
    simp only [h]

private theorem unorderedPairProjection_fixed_vectors (n : ℕ) :
    Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)
        (unorderedPairProjection n) (haarIdentityVector n) = haarIdentityVector n ∧
      Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)
        (unorderedPairProjection n) (haarSwapVector n) = haarSwapVector n := by
  constructor
  · ext i
    change (unorderedPairProjection n *ᵥ fun j => if j.2 = j.1 then 1 else 0) i = _
    rw [unorderedPairProjection, Matrix.mulVec_diagonal]
    change (if i.1 = i.2 ∨ i.1 = i.2.swap then 1 else 0 : ℂ) *
      (if i.2 = i.1 then 1 else 0) = if i.2 = i.1 then 1 else 0
    by_cases h : i.2 = i.1 <;> simp [h]
  · ext i
    change (unorderedPairProjection n *ᵥ fun j => if j.2 = j.1.swap then 1 else 0) i = _
    rw [unorderedPairProjection, Matrix.mulVec_diagonal]
    change (if i.1 = i.2 ∨ i.1 = i.2.swap then 1 else 0 : ℂ) *
      (if i.2 = i.1.swap then 1 else 0) = if i.2 = i.1.swap then 1 else 0
    by_cases h : i.2 = i.1.swap <;> simp [h]

private theorem toEuclideanCLM_haarPairProjection (n : ℕ) :
    Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ) (haarPairProjection n) =
      (haarPairInvariant n).starProjection := by
  exact StarAlgEquiv.apply_symm_apply _ _

private theorem mul_haarPairProjection_of_fixed {n : ℕ}
    (A : Matrix (FourierMomentIndex n) (FourierMomentIndex n) ℂ)
    (hI : Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)
      A (haarIdentityVector n) = haarIdentityVector n)
    (hS : Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)
      A (haarSwapVector n) = haarSwapVector n) :
    A * haarPairProjection n = haarPairProjection n := by
  apply Matrix.toEuclideanCLM.injective
  rw [map_mul]
  let T := Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)
  change T A * T (haarPairProjection n) = T (haarPairProjection n)
  rw [show T (haarPairProjection n) = _ from toEuclideanCLM_haarPairProjection n]
  apply ContinuousLinearMap.ext
  intro x
  change Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)
    A ((haarPairInvariant n).starProjection x) = (haarPairInvariant n).starProjection x
  have hv := (haarPairInvariant n).starProjection_apply_mem x
  change (haarPairInvariant n).starProjection x ∈ Submodule.span ℂ _ at hv
  generalize (haarPairInvariant n).starProjection x = y at hv ⊢
  induction hv using Submodule.span_induction with
  | mem y hy =>
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact hI
    · rw [Set.mem_singleton_iff] at hy
      exact hy ▸ hS
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul r y _ hy => simp [hy]

private theorem haarPairProjection_idempotent (n : ℕ) :
    haarPairProjection n * haarPairProjection n = haarPairProjection n := by
  apply Matrix.toEuclideanCLM.injective
  rw [map_mul]
  let T := Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)
  change T (haarPairProjection n) * T (haarPairProjection n) = T (haarPairProjection n)
  rw [show T (haarPairProjection n) = _ from toEuclideanCLM_haarPairProjection n]
  exact (haarPairInvariant n).isIdempotentElem_starProjection

private theorem haarPairProjection_conjTranspose (n : ℕ) : (haarPairProjection n)ᴴ = haarPairProjection n := by
  change star (haarPairProjection n) = _
  let e := Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)
  let H := (haarPairInvariant n).starProjection
  have hH : star H = H := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (haarPairInvariant n).starProjection_isSymmetric
  exact (map_star e.symm H).symm.trans (congrArg e.symm hH)

private theorem unorderedPairProjection_conjTranspose (n : ℕ) :
    (unorderedPairProjection n)ᴴ = unorderedPairProjection n := by
  rw [unorderedPairProjection, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  change star (if i.1 = i.2 ∨ i.1 = i.2.swap then (1 : ℂ) else 0) = _
  split_ifs
  · exact star_one _
  · exact star_zero _

private theorem unorderedPairProjection_idempotent (n : ℕ) :
    unorderedPairProjection n * unorderedPairProjection n = unorderedPairProjection n := by
  rw [unorderedPairProjection, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  change (if i.1 = i.2 ∨ i.1 = i.2.swap then 1 else 0 : ℂ) *
    (if i.1 = i.2 ∨ i.1 = i.2.swap then 1 else 0) = _
  split_ifs <;> simp

private theorem fourierTensor_haarPairProjection (n : ℕ) :
    fourierTensor n * haarPairProjection n = haarPairProjection n :=
  mul_haarPairProjection_of_fixed _ (fourierTensor_fixed_vectors n).1 (fourierTensor_fixed_vectors n).2

private theorem unorderedPairProjection_haarPairProjection (n : ℕ) :
    unorderedPairProjection n * haarPairProjection n = haarPairProjection n :=
  mul_haarPairProjection_of_fixed _ (unorderedPairProjection_fixed_vectors n).1
    (unorderedPairProjection_fixed_vectors n).2

private theorem haarPairProjection_fourierTensor (n : ℕ) :
    haarPairProjection n * fourierTensor n = haarPairProjection n := by
  have hV : (fourierTensor n)ᴴ * fourierTensor n = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (fourierTensor_unitary n)
  have h : (fourierTensor n)ᴴ * haarPairProjection n = haarPairProjection n := by
    conv_lhs => rw [← fourierTensor_haarPairProjection n, ← mul_assoc, hV, one_mul]
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    haarPairProjection_conjTranspose] using congrArg Matrix.conjTranspose h

private theorem haarPairProjection_unorderedPairProjection (n : ℕ) :
    haarPairProjection n * unorderedPairProjection n = haarPairProjection n := by
  simpa only [Matrix.conjTranspose_mul, haarPairProjection_conjTranspose,
    unorderedPairProjection_conjTranspose] using
    congrArg Matrix.conjTranspose (unorderedPairProjection_haarPairProjection n)

/-- The Fourier tensor compressed to the straight and swapped coordinates on
both its input and output. -/
def compressedPairFourier (n : ℕ) : Matrix (FourierMomentIndex n) (FourierMomentIndex n) ℂ :=
  unorderedPairProjection n * fourierTensor n * unorderedPairProjection n

theorem fourierPairKernel_cube_sub_haar (n : ℕ) :
    fourierPairKernel n ^ 3 - haarPairProjection n =
      fourierTensor n * (compressedPairFourier n - haarPairProjection n) ^ 2 := by
  let V := fourierTensor n
  let P := unorderedPairProjection n
  let H := haarPairProjection n
  let C := compressedPairFourier n
  have hVH : V * H = H := fourierTensor_haarPairProjection n
  have hPH : P * H = H := unorderedPairProjection_haarPairProjection n
  have hHP : H * P = H := haarPairProjection_unorderedPairProjection n
  have hHV : H * V = H := haarPairProjection_fourierTensor n
  have hHH : H * H = H := haarPairProjection_idempotent n
  have hPP : P * P = P := unorderedPairProjection_idempotent n
  have hCH : C * H = H := by
    change (P * V * P) * H = H
    rw [mul_assoc, hPH, mul_assoc, hVH, hPH]
  have hHC : H * C = H := by
    change H * (P * V * P) = H
    rw [← mul_assoc, ← mul_assoc, hHP, hHV, hHP]
  have hsq : (C - H) ^ 2 = C * C - H := by
    rw [pow_two, sub_mul, mul_sub, mul_sub, hCH, hHC, hHH, sub_self, sub_zero]
  change fourierPairKernel n ^ 3 - H = V * (C - H) ^ 2
  calc
    _ = V * (C * C) - H := by
      rw [fourierPairKernel_eq_tensor_mul_projection, pow_succ, pow_two]
      change V * P * (V * P) * (V * P) - H = V * ((P * V * P) * (P * V * P)) - H
      rw [show (P * V * P) * (P * V * P) = P * V * (P * P) * V * P by
        simp only [mul_assoc]]
      rw [hPP]
      simp only [mul_assoc]
    _ = _ := by rw [hsq, mul_sub, hVH]

/-- A `2 / sqrt n` bound on the single compressed Fourier tensor yields a
`4 / n` bound on the three-layer moment in the operator norm induced by
the Hilbert–Schmidt norm on the two-copy space. -/
theorem fourierPairKernel_cube_gap_of_compression {n : ℕ} (hn : 2 ≤ n)
    (hcompression : ‖compressedPairFourier n - haarPairProjection n‖ ≤ 2 / Real.sqrt n) :
    ‖fourierPairKernel n ^ 3 - haarPairProjection n‖ ≤ 4 / n := by
  let : NeZero n := ⟨by omega⟩
  have hV : ‖fourierTensor n‖ = 1 := norm_of_conjTranspose_mul_self_eq_one _
    (Matrix.mem_unitaryGroup_iff'.mp (fourierTensor_unitary n))
  rw [fourierPairKernel_cube_sub_haar]
  calc
    _ ≤ ‖fourierTensor n‖ * ‖(compressedPairFourier n - haarPairProjection n) ^ 2‖ := norm_mul_le _ _
    _ ≤ ‖compressedPairFourier n - haarPairProjection n‖ ^ 2 := by
      rw [hV, one_mul]
      exact norm_pow_le _ _
    _ ≤ (2 / Real.sqrt n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcompression 2
    _ = _ := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      norm_num

private def isStraight {n : ℕ} (i : FourierMomentIndex n) : Prop := i.2 = i.1

private def isDistinctSwap {n : ℕ} (i : FourierMomentIndex n) : Prop :=
  i.2 = i.1.swap ∧ i.1 ≠ i.1.swap

private def pairSupported {n : ℕ} (i : FourierMomentIndex n) : Prop :=
  isStraight i ∨ isDistinctSwap i

private theorem pairSupported_iff {n : ℕ} (i : FourierMomentIndex n) :
    pairSupported i ↔ i.1 = i.2 ∨ i.1 = i.2.swap := by
  have hswap : i.2 = i.1.swap ↔ i.1 = i.2.swap := by
    constructor <;> intro h <;> simpa using congrArg Prod.swap h.symm
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact Or.inl h.symm
    · exact Or.inr (hswap.mp h)
  · rintro (h | h)
    · exact Or.inl h.symm
    · have hs := hswap.mpr h
      by_cases hi : i.1 = i.1.swap
      · exact Or.inl (hs.trans hi.symm)
      · exact Or.inr ⟨hs, hi⟩

private theorem sum_on_straight {α : Type*} [AddCommMonoid α] {n : ℕ}
    (f : FourierMomentIndex n → α) :
    (∑ i, if isStraight i then f i else 0) = ∑ p, f (p, p) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine (Finset.sum_eq_single p (fun q _ hq => ite_eq_right hq) (by simp)).trans ?_
  exact ite_eq_left rfl

private theorem sum_on_distinctSwap {α : Type*} [AddCommMonoid α] {n : ℕ}
    (f : FourierMomentIndex n → α) :
    (∑ i, if isDistinctSwap i then f i else 0) =
      ∑ p, if p = p.swap then 0 else f (p, p.swap) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p = p.swap
  · have hz (q : FourierPairIndex n) : ¬ isDistinctSwap (p, q) := fun h => h.2 hp
    simp only [hz, ite_false, Finset.sum_const_zero, ite_eq_left hp]
  · rw [ite_eq_right hp]
    refine (Finset.sum_eq_single p.swap (fun q _ hq => ite_eq_right fun h => hq h.1) (by simp)).trans ?_
    exact ite_eq_left (show isDistinctSwap (p, p.swap) from ⟨rfl, hp⟩)

private theorem sum_on_pairSupported {α : Type*} [AddCommMonoid α] {n : ℕ}
    (f : FourierMomentIndex n → α) :
    (∑ i, if pairSupported i then f i else 0) =
      (∑ p, f (p, p)) + ∑ p, if p = p.swap then 0 else f (p, p.swap) := by
  have h (i : FourierMomentIndex n) : (if pairSupported i then f i else 0) =
      (if isStraight i then f i else 0) + (if isDistinctSwap i then f i else 0) := by
    by_cases hs : isStraight i
    · have hd : ¬ isDistinctSwap i := fun hd => hd.2 (hs.symm.trans hd.1)
      simp [pairSupported, hs, hd]
    · simp [pairSupported, hs]
  simp_rw [h]
  rw [Finset.sum_add_distrib, sum_on_straight, sum_on_distinctSwap]

private def applyEuclidean {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (x : EuclideanSpace ℂ κ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)

private theorem applyEuclidean_norm_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (x : EuclideanSpace ℂ κ) :
    ‖applyEuclidean A x‖ ≤ ‖A‖ * ‖x‖ := Matrix.l2_opNorm_mulVec A x

private def straightCoordinates {n : ℕ} (x : EuclideanSpace ℂ (FourierMomentIndex n)) :
    EuclideanSpace ℂ (FourierPairIndex n) := WithLp.toLp 2 fun p => x (p, p)

private def maskDistinct {n : ℕ} (x : EuclideanSpace ℂ (FourierPairIndex n)) :
    EuclideanSpace ℂ (FourierPairIndex n) := WithLp.toLp 2 fun p => if p = p.swap then 0 else x p

private def distinctSwapCoordinates {n : ℕ} (x : EuclideanSpace ℂ (FourierMomentIndex n)) :
    EuclideanSpace ℂ (FourierPairIndex n) :=
  maskDistinct (WithLp.toLp 2 fun p => x (p, p.swap))

private theorem maskDistinct_norm_le {n : ℕ} (x : EuclideanSpace ℂ (FourierPairIndex n)) :
    ‖maskDistinct x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun p _ => ?_
  change ‖(if p = p.swap then (0 : ℂ) else x p)‖ ^ 2 ≤ _
  split <;> simp

private theorem pairCoordinates_sq {n : ℕ} (x : EuclideanSpace ℂ (FourierMomentIndex n)) :
    ‖straightCoordinates x‖ ^ 2 + ‖distinctSwapCoordinates x‖ ^ 2 =
      ∑ i, if pairSupported i then ‖x i‖ ^ 2 else 0 := by
  rw [sum_on_pairSupported, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  change ‖(if p = p.swap then (0 : ℂ) else x (p, p.swap))‖ ^ 2 = _
  split <;> simp

private theorem pairCoordinates_sq_le {n : ℕ} (x : EuclideanSpace ℂ (FourierMomentIndex n)) :
    ‖straightCoordinates x‖ ^ 2 + ‖distinctSwapCoordinates x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [pairCoordinates_sq, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun i _ => by
    split
    · exact le_rfl
    · positivity

/-- The Fourier compression between straight and distinct-swapped coordinates. -/
def mixedPairFourier (n : ℕ) : Matrix (FourierMomentIndex n) (FourierMomentIndex n) ℂ :=
  Matrix.of fun i j =>
    if (isStraight i ∧ isDistinctSwap j) ∨ (isDistinctSwap i ∧ isStraight j) then
      fourierTensor n i j
    else 0

private theorem mixedPairFourier_coordinates {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℂ (FourierMomentIndex n)) :
    straightCoordinates (applyEuclidean (mixedPairFourier n) x) =
      applyEuclidean (fourierDifferenceBlock n) (distinctSwapCoordinates x) ∧
      distinctSwapCoordinates (applyEuclidean (mixedPairFourier n) x) =
        maskDistinct (applyEuclidean (fourierDifferenceBlock n) (straightCoordinates x)) := by
  constructor
  · ext p
    change (∑ j, mixedPairFourier n (p, p) j * x j) =
      ∑ q, fourierDifferenceBlock n p q * (if q = q.swap then 0 else x (q, q.swap))
    have h (j : FourierMomentIndex n) : mixedPairFourier n (p, p) j * x j =
        if isDistinctSwap j then fourierTensor n (p, p) j * x j else 0 := by
      by_cases hj : isDistinctSwap j
      · simp [mixedPairFourier, isStraight, hj]
      · have hp : ¬ isDistinctSwap (p, p) := fun h => h.2 h.1
        simp [mixedPairFourier, hj, hp]
    simp_rw [h]
    rw [sum_on_distinctSwap]
    refine Finset.sum_congr rfl fun q _ => ?_
    split <;> simp [(fourierTensor_mixed_orientation p q).1]
  · ext p
    change (if p = p.swap then 0 else ∑ j, mixedPairFourier n (p, p.swap) j * x j) =
      if p = p.swap then 0 else ∑ q, fourierDifferenceBlock n p q * x (q, q)
    by_cases hp : p = p.swap
    · simp only [ite_eq_left hp]
    · simp only [ite_eq_right hp]
      have h (j : FourierMomentIndex n) : mixedPairFourier n (p, p.swap) j * x j =
          if isStraight j then fourierTensor n (p, p.swap) j * x j else 0 := by
        have hs : ¬ isStraight (p, p.swap) := Ne.symm hp
        by_cases hj : isStraight j <;> simp [mixedPairFourier, isDistinctSwap, hp, hs, hj]
      simp_rw [h]
      rw [sum_on_straight]
      simp_rw [(fourierTensor_mixed_orientation p _).2]

private theorem mixedPairFourier_supported {n : ℕ} (x : EuclideanSpace ℂ (FourierMomentIndex n))
    (i : FourierMomentIndex n) (hi : ¬ pairSupported i) : applyEuclidean (mixedPairFourier n) x i = 0 := by
  have hs : ¬ isStraight i := fun h => hi (Or.inl h)
  have hd : ¬ isDistinctSwap i := fun h => hi (Or.inr h)
  change (∑ j, mixedPairFourier n i j * x j) = 0
  simp [mixedPairFourier, hs, hd]

/-- The mixed part on the disjoint straight and distinct-swapped coordinates
has the same bound as a single mixed block. -/
theorem mixedPairFourier_norm_le {n : ℕ} [NeZero n] :
    ‖mixedPairFourier n‖ ≤ (Real.sqrt n)⁻¹ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) fun x => ?_
  change ‖applyEuclidean (mixedPairFourier n) x‖ ≤ _
  let y := applyEuclidean (mixedPairFourier n) x
  have hnorm : ‖y‖ ^ 2 = ‖straightCoordinates y‖ ^ 2 + ‖distinctSwapCoordinates y‖ ^ 2 := by
    rw [pairCoordinates_sq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : pairSupported i
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi, show y i = 0 from mixedPairFourier_supported x i hi]
      simp
  obtain ⟨hstraight, hswap⟩ := mixedPairFourier_coordinates x
  have hstraight_norm : ‖straightCoordinates y‖ ≤ (Real.sqrt n)⁻¹ * ‖distinctSwapCoordinates x‖ := by
    rw [hstraight]
    exact (applyEuclidean_norm_le _ _).trans
      (mul_le_mul_of_nonneg_right fourierDifferenceBlock_norm_le (norm_nonneg _))
  have hswap_norm : ‖distinctSwapCoordinates y‖ ≤ (Real.sqrt n)⁻¹ * ‖straightCoordinates x‖ := by
    rw [hswap]
    exact (maskDistinct_norm_le _).trans ((applyEuclidean_norm_le _ _).trans
      (mul_le_mul_of_nonneg_right fourierDifferenceBlock_norm_le (norm_nonneg _)))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hnorm, mul_pow]
  calc
    _ ≤ ((Real.sqrt n)⁻¹ * ‖distinctSwapCoordinates x‖) ^ 2 +
      ((Real.sqrt n)⁻¹ * ‖straightCoordinates x‖) ^ 2 :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) hstraight_norm 2)
          (pow_le_pow_left₀ (norm_nonneg _) hswap_norm 2)
    _ = ((Real.sqrt n)⁻¹) ^ 2 *
      (‖straightCoordinates x‖ ^ 2 + ‖distinctSwapCoordinates x‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pairCoordinates_sq_le x) (sq_nonneg _)

private def distinctSwapVector (n : ℕ) : EuclideanSpace ℂ (FourierMomentIndex n) :=
  WithLp.toLp 2 fun i => if isDistinctSwap i then 1 else 0

private def collisionVector (n : ℕ) : EuclideanSpace ℂ (FourierMomentIndex n) :=
  WithLp.toLp 2 fun i => if isStraight i ∧ i.1 = i.1.swap then 1 else 0

private theorem distinctSwapVector_eq_sub (n : ℕ) :
    distinctSwapVector n = haarSwapVector n - collisionVector n := by
  ext i
  simp only [distinctSwapVector, haarSwapVector, collisionVector, WithLp.ofLp_sub,
    WithLp.ofLp_toLp, Pi.sub_apply]
  by_cases hs : i.2 = i.1.swap
  · by_cases hp : i.1 = i.1.swap
    · have hT : ¬ isDistinctSwap i := fun h => h.2 hp
      have hC : isStraight i ∧ i.1 = i.1.swap := ⟨hs.trans hp.symm, hp⟩
      simp only [ite_eq_right hT, ite_eq_left hs, ite_eq_left hC, sub_self]
    · have hT : isDistinctSwap i := ⟨hs, hp⟩
      have hC : ¬ (isStraight i ∧ i.1 = i.1.swap) := fun h => hp h.2
      simp only [ite_eq_left hT, ite_eq_left hs, ite_eq_right hC, sub_zero]
  · have hT : ¬ isDistinctSwap i := fun h => hs h.1
    have hC : ¬ (isStraight i ∧ i.1 = i.1.swap) := fun h => hs (h.1.trans h.2)
    simp only [ite_eq_right hT, ite_eq_right hs, ite_eq_right hC, sub_self]

private theorem collisionVector_norm (n : ℕ) : ‖collisionVector n‖ = Real.sqrt n := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ i : FourierMomentIndex n, if isStraight i ∧ i.1 = i.1.swap then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖(if isStraight i ∧ i.1 = i.1.swap then (1 : ℂ) else 0)‖ ^ 2 = _
      split <;> simp
    _ = ∑ p : FourierPairIndex n, if p = p.swap then (1 : ℝ) else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p = p.swap
      · rw [ite_eq_left hp]
        refine (Finset.sum_eq_single p (fun q _ hq => ite_eq_right fun h => hq h.1) (by simp)).trans ?_
        exact ite_eq_left (show isStraight (p, p) ∧ p = p.swap from ⟨rfl, hp⟩)
      · have hz (q : FourierPairIndex n) : ¬ (isStraight (p, q) ∧ p = p.swap) := fun h => hp h.2
        simp only [hz, ite_false, Finset.sum_const_zero, ite_eq_right hp]
    _ = n := by
      have hp (p : FourierPairIndex n) : p = p.swap ↔ p.1 = p.2 :=
        ⟨congrArg Prod.fst, fun h => Prod.ext h h.symm⟩
      simp_rw [hp]
      rw [Fintype.sum_prod_type]
      have hrow (a : Fin n) : (∑ b : Fin n, if a = b then (1 : ℝ) else 0) = 1 := by
        simp
      simp [hrow]

private theorem distinctSwapVector_norm_le (n : ℕ) : ‖distinctSwapVector n‖ ≤ n := by
  apply (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg n)).mp
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ i : FourierMomentIndex n, if isDistinctSwap i then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖(if isDistinctSwap i then (1 : ℂ) else 0)‖ ^ 2 = _
      split <;> simp
    _ = ∑ p : FourierPairIndex n, if p = p.swap then (0 : ℝ) else 1 :=
      sum_on_distinctSwap fun _ => (1 : ℝ)
    _ ≤ ∑ _ : FourierPairIndex n, (1 : ℝ) := by
      exact Finset.sum_le_sum fun p _ => by split <;> norm_num
    _ = (n : ℝ) ^ 2 := by simp [Fintype.card_prod, pow_two]

private def outerEuclidean {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.vecMulVec (WithLp.ofLp x) (star (WithLp.ofLp y))

private theorem applyEuclidean_outer {ι : Type*} [Fintype ι] (x y z : EuclideanSpace ℂ ι) :
    applyEuclidean (outerEuclidean x y) z = ⟪y, z⟫_ℂ • x := by
  rw [applyEuclidean, outerEuclidean, Matrix.vecMulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  ext i
  exact mul_comm _ _

private theorem applyEuclidean_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℂ) (x : EuclideanSpace ℂ κ) :
    applyEuclidean (A + B) x = applyEuclidean A x + applyEuclidean B x := by
  rw [applyEuclidean, Matrix.add_mulVec]
  rfl

private theorem applyEuclidean_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ℂ) (A : Matrix ι κ ℂ) (x : EuclideanSpace ℂ κ) :
    applyEuclidean (a • A) x = a • applyEuclidean A x := by
  rw [applyEuclidean, Matrix.smul_mulVec]
  rfl

private def sameOrientationFourier (n : ℕ) : Matrix (FourierMomentIndex n) (FourierMomentIndex n) ℂ :=
  (n : ℂ)⁻¹ ^ 2 • (outerEuclidean (haarIdentityVector n) (haarIdentityVector n) +
    outerEuclidean (distinctSwapVector n) (distinctSwapVector n))

private theorem orientation_cases {n : ℕ} (i : FourierMomentIndex n) :
    (isStraight i ∧ ¬isDistinctSwap i) ∨ (¬isStraight i ∧ isDistinctSwap i) ∨
      (¬isStraight i ∧ ¬isDistinctSwap i) := by
  by_cases hs : isStraight i
  · exact Or.inl ⟨hs, fun hd => hd.2 (hs.symm.trans hd.1)⟩
  · by_cases hd : isDistinctSwap i
    · exact Or.inr (Or.inl ⟨hs, hd⟩)
    · exact Or.inr (Or.inr ⟨hs, hd⟩)

private theorem compressedPairFourier_eq_parts (n : ℕ) :
    compressedPairFourier n = mixedPairFourier n + sameOrientationFourier n := by
  funext i j
  have hleft : compressedPairFourier n i j =
      (if pairSupported i then 1 else 0) * fourierTensor n i j *
        (if pairSupported j then 1 else 0) := by
    rw [compressedPairFourier, unorderedPairProjection, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [pairSupported_iff]
  have hright : sameOrientationFourier n i j = (n : ℂ)⁻¹ ^ 2 *
      ((if isStraight i then 1 else 0) * (if isStraight j then 1 else 0) +
        (if isDistinctSwap i then 1 else 0) * (if isDistinctSwap j then 1 else 0)) := by
    simp only [sameOrientationFourier, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      outerEuclidean, Matrix.vecMulVec_apply, haarIdentityVector, distinctSwapVector,
      WithLp.ofLp_toLp, Pi.star_apply, isStraight]
    have h (p : Prop) [Decidable p] : star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
      split_ifs
      · exact star_one _
      · exact star_zero _
    rw [h, h]
    by_cases hi : i.2 = i.1 <;> by_cases hj : j.2 = j.1 <;> simp [hi, hj]
  have hstraight (hi : isStraight i) (hj : isStraight j) : fourierTensor n i j = (n : ℂ)⁻¹ ^ 2 := by
    have hi' : i = (i.1, i.1) := Prod.ext rfl hi
    have hj' : j = (j.1, j.1) := Prod.ext rfl hj
    calc
      _ = fourierTensor n (i.1, i.1) (j.1, j.1) := congrArg₂ (fourierTensor n) hi' hj'
      _ = _ := (fourierTensor_same_orientation i.1 j.1).1
  have hswap (hi : isDistinctSwap i) (hj : isDistinctSwap j) :
      fourierTensor n i j = (n : ℂ)⁻¹ ^ 2 := by
    have hi' : i = (i.1, i.1.swap) := Prod.ext rfl hi.1
    have hj' : j = (j.1, j.1.swap) := Prod.ext rfl hj.1
    calc
      _ = fourierTensor n (i.1, i.1.swap) (j.1, j.1.swap) :=
        congrArg₂ (fourierTensor n) hi' hj'
      _ = _ := (fourierTensor_same_orientation i.1 j.1).2
  rw [hleft, Matrix.add_apply, hright]
  rcases orientation_cases i with ⟨hiS, hiT⟩ | ⟨hiS, hiT⟩ | ⟨hiS, hiT⟩ <;>
    rcases orientation_cases j with ⟨hjS, hjT⟩ | ⟨hjS, hjT⟩ | ⟨hjS, hjT⟩ <;>
    simp [mixedPairFourier, pairSupported, hiS, hiT, hjS, hjT, hstraight, hswap]

private theorem sameOrientationFourier_norm_on_orthogonal {n : ℕ} [NeZero n]
    {x : EuclideanSpace ℂ (FourierMomentIndex n)} (hx : x ∈ (haarPairInvariant n)ᗮ) :
    ‖applyEuclidean (sameOrientationFourier n) x‖ ≤ (Real.sqrt n)⁻¹ * ‖x‖ := by
  have hI : ⟪haarIdentityVector n, x⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_insert _ _)) hx
  have hS : ⟪haarSwapVector n, x⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hx
  have hD : ⟪distinctSwapVector n, x⟫_ℂ = -⟪collisionVector n, x⟫_ℂ := by
    rw [distinctSwapVector_eq_sub, inner_sub_left, hS, zero_sub]
  rw [sameOrientationFourier, applyEuclidean_smul, applyEuclidean_add, applyEuclidean_outer,
    applyEuclidean_outer, hI, zero_smul, zero_add, hD, norm_smul, norm_smul, norm_neg]
  have hscale : ‖(n : ℂ)⁻¹ ^ 2‖ = ((n : ℝ)⁻¹) ^ 2 := by
    rw [norm_pow, norm_inv, ← Complex.ofReal_natCast, Complex.norm_real,
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
  rw [hscale]
  calc
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((Real.sqrt n * ‖x‖) * n) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact mul_le_mul ((norm_inner_le_norm _ _).trans_eq (by rw [collisionVector_norm]))
        (distinctSwapVector_norm_le n) (norm_nonneg _) (by positivity)
    _ = _ := by
      let r := Real.sqrt n
      have hroot : r ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
      have hpos : 0 < r := Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
      change ((n : ℝ)⁻¹) ^ 2 * ((r * ‖x‖) * n) = r⁻¹ * ‖x‖
      rw [← hroot]
      field_simp

/-- On the complement of the identity and swap invariants, the compressed
Fourier tensor has operator norm at most `2 / sqrt n`. -/
theorem compressedPairFourier_gap {n : ℕ} (hn : 2 ≤ n) :
    ‖compressedPairFourier n - haarPairProjection n‖ ≤ 2 / Real.sqrt n := by
  let : NeZero n := ⟨by omega⟩
  let H := (haarPairInvariant n).starProjection
  let T := Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)
  let C := compressedPairFourier n
  have hT : T (haarPairProjection n) = H := toEuclideanCLM_haarPairProjection n
  have hCH : C * haarPairProjection n = haarPairProjection n := by
    change compressedPairFourier n * haarPairProjection n = _
    rw [compressedPairFourier, mul_assoc, unorderedPairProjection_haarPairProjection,
      mul_assoc, fourierTensor_haarPairProjection, unorderedPairProjection_haarPairProjection]
  have hcomp : T C * H = H := by rw [← hT, ← map_mul, hCH]
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  let y := x - H x
  have hy : y ∈ (haarPairInvariant n)ᗮ := (haarPairInvariant n).sub_starProjection_mem_orthogonal x
  have hy_norm : ‖y‖ ≤ ‖x‖ := by
    have heq : y = (haarPairInvariant n)ᗮ.starProjection x := by
      rw [Submodule.starProjection_orthogonal]
      rfl
    rw [heq]
    exact (haarPairInvariant n)ᗮ.norm_starProjection_apply_le x
  have hfix : T C (H x) = H x :=
    congrArg (fun A : EuclideanSpace ℂ (FourierMomentIndex n) →L[ℂ] _ => A x) hcomp
  have heq : T (C - haarPairProjection n) x = applyEuclidean C y := by
    rw [map_sub]
    change T C x - T (haarPairProjection n) x = T C (x - H x)
    rw [hT, map_sub, hfix]
  change ‖T (C - haarPairProjection n) x‖ ≤ _
  rw [heq]
  change ‖applyEuclidean (compressedPairFourier n) y‖ ≤ _
  rw [compressedPairFourier_eq_parts, applyEuclidean_add]
  have hmixed : ‖applyEuclidean (mixedPairFourier n) y‖ ≤ (Real.sqrt n)⁻¹ * ‖y‖ :=
    (applyEuclidean_norm_le _ _).trans
      (mul_le_mul_of_nonneg_right mixedPairFourier_norm_le (norm_nonneg _))
  have hsurvive := sameOrientationFourier_norm_on_orthogonal hy
  calc
    _ ≤ ‖applyEuclidean (mixedPairFourier n) y‖ + ‖applyEuclidean (sameOrientationFourier n) y‖ :=
      norm_add_le _ _
    _ ≤ (Real.sqrt n)⁻¹ * ‖y‖ + (Real.sqrt n)⁻¹ * ‖y‖ := add_le_add hmixed hsurvive
    _ = (2 / Real.sqrt n) * ‖y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy_norm (by positivity)

/-- For the uniform law on three independent chirp tuples, the fourth-entry
moment differs from the identity/swap projection by at most `4 / n` in the
operator norm induced by Hilbert–Schmidt norm. The estimate is uniform in the
level and chirp modulus once `n ^ 2 ≤ m`. -/
theorem threeFourierChirpLayers_haar_gap {n m s : ℕ} (hn : 2 ≤ n) (hnm : n ^ 2 ≤ m) :
    ‖uniformTwoCopyMoment (threeFourierChirpLayers n s (m := m)) - haarPairProjection n‖ ≤ 4 / n := by
  rw [threeFourierChirpLayers_twoCopyMoment hnm]
  exact fourierPairKernel_cube_gap_of_compression hn (compressedPairFourier_gap hn)

/-- The same Hilbert–Schmidt operator bound for the actual anchored port
and fixed schedule settings. -/
theorem mixer_haar_gap_at_port {F : Barrier} {d : Mesh} {R : ℝ} {s₀ s : ℕ}
    (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) (z : Draw t)
    (hs : 0 < s) (hs₀ : s ≤ s₀) (hdim : 2 ≤ D d R s) :
    ‖uniformTwoCopyMoment (fun a : Fin 3 → Fin 4 → Fin t.modulus =>
      mixer t u (Function.update z u (a, (z u).2)) s) - haarPairProjection (D d R s)‖ ≤ 4 / D d R s := by
  rw [mixer_twoCopyMoment_at_port t hR u z hs hs₀]
  exact fourierPairKernel_cube_gap_of_compression hdim (compressedPairFourier_gap hdim)

end QG.Scalar.Records
