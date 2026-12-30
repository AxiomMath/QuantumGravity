import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import QG.Scalar.BlackHoles.Microscopic.Residence.MixingBounds
import QG.Scalar.BlackHoles.Records.Histories.PairGap

/-! The two-copy Haar average for the shared mixer on a finite level.
The known finite-design norm estimate identifies its invariant projection. -/

noncomputable section

open MeasureTheory
open scoped BigOperators Classical ComplexConjugate Kronecker Matrix

namespace QG.Scalar.Microscopic
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.Scalar.Records

section Projection

open scoped Matrix.Norms.L2Operator

private abbrev PairMatrix (n : ℕ) := Matrix (FourierMomentIndex n) (FourierMomentIndex n) ℂ

private local instance pairMatrixContinuousENorm (n : ℕ) : ContinuousENorm (PairMatrix n) :=
  SeminormedAddGroup.toContinuousENorm

/-- The two ordinary and two conjugate copies of a level matrix. -/
def mixerTwoCopyTensor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : PairMatrix n :=
  (A ⊗ₖ A) ⊗ₖ (A ⊗ₖ A).map (starRingEnd ℂ)

private theorem mixerTwoCopyTensor_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    mixerTwoCopyTensor (A * B) = mixerTwoCopyTensor A * mixerTwoCopyTensor B := by
  simp only [mixerTwoCopyTensor, Matrix.mul_kronecker_mul, Matrix.map_mul]

private theorem mixerTwoCopyTensor_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    mixerTwoCopyTensor Aᴴ = (mixerTwoCopyTensor A)ᴴ := by
  simp only [mixerTwoCopyTensor, Matrix.conjTranspose_kronecker]
  congr 1
  ext i j
  simp

private theorem mixerTwoCopyTensor_continuous (n : ℕ) :
    Continuous (fun u : LevelMixer n => mixerTwoCopyTensor u.val) := by
  apply continuous_matrix
  intro i j
  let entry (i j : Fin n) (u : LevelMixer n) := u.val i j
  have hc (i j : Fin n) : Continuous (entry i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  change Continuous (fun u => (entry i.1.1 j.1.1 u * entry i.1.2 j.1.2 u) *
    star (entry i.2.1 j.2.1 u * entry i.2.2 j.2.2 u))
  exact ((hc _ _).mul (hc _ _)).mul (continuous_star.comp ((hc _ _).mul (hc _ _)))

/-- The normalized Haar expectation of the four matrix entries. -/
def mixerHaarTwoCopyMoment (n : ℕ) : PairMatrix n :=
  ∫ u : LevelMixer n, mixerTwoCopyTensor u.val ∂levelMixerHaar n

private theorem mixerTwoCopyTensor_integrable (n : ℕ) :
    Integrable (fun u : LevelMixer n => mixerTwoCopyTensor u.val) (levelMixerHaar n) :=
  (mixerTwoCopyTensor_continuous n).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Any fixed unitary on the same level fixes the Haar average by left translation. -/
theorem mixerHaarTwoCopyMoment_fixed (n : ℕ) (v : LevelMixer n) :
    mixerTwoCopyTensor v.val * mixerHaarTwoCopyMoment n = mixerHaarTwoCopyMoment n := by
  let f (u : LevelMixer n) := mixerTwoCopyTensor u.val
  let L := ContinuousLinearMap.mul ℂ (PairMatrix n) (mixerTwoCopyTensor v.val)
  change L (∫ u, f u ∂levelMixerHaar n) = _
  have h : Integrable f (levelMixerHaar n) := mixerTwoCopyTensor_integrable n
  rw [← L.integral_comp_comm h]
  calc
    _ = ∫ u : LevelMixer n, f (v * u) ∂levelMixerHaar n := by
      apply integral_congr_ae
      filter_upwards [] with u
      change mixerTwoCopyTensor v.val * mixerTwoCopyTensor u.val =
        mixerTwoCopyTensor (v.val * u.val)
      exact (mixerTwoCopyTensor_mul _ _).symm
    _ = _ := integral_mul_left_eq_self f v

private def mixerPairMatrix {n : ℕ} (v : LevelMixer n) :
    Matrix (FourierPairIndex n) (FourierPairIndex n) ℂ :=
  v.val ⊗ₖ v.val

private theorem mixerPairMatrix_mul_conjTranspose {n : ℕ} (v : LevelMixer n) :
    mixerPairMatrix v * (mixerPairMatrix v)ᴴ = 1 := by
  have h : v.val * v.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp v.property
  rw [mixerPairMatrix, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    h, Matrix.one_kronecker_one]

private theorem mixerPairMatrix_rows {n : ℕ} (v : LevelMixer n) (p q : FourierPairIndex n) :
    (∑ r, mixerPairMatrix v p r * conj (mixerPairMatrix v q r)) = if q = p then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Complex.star_def,
    eq_comm] using congrArg (fun (A : Matrix (FourierPairIndex n) (FourierPairIndex n) ℂ) => A p q)
    (mixerPairMatrix_mul_conjTranspose v)

private theorem mixerPairMatrix_swap_right {n : ℕ} (v : LevelMixer n) (p q : FourierPairIndex n) :
    mixerPairMatrix v p q.swap = mixerPairMatrix v p.swap q :=
  mul_comm _ _

private theorem mixerTensor_mulVec_pairIndicator {n : ℕ} (v : LevelMixer n) (i : FourierMomentIndex n)
    (g : FourierPairIndex n → FourierPairIndex n) :
    (mixerTwoCopyTensor v.val *ᵥ fun j => if j.2 = g j.1 then 1 else 0) i =
      ∑ p, mixerPairMatrix v i.1 p * conj (mixerPairMatrix v i.2 (g p)) := by
  change (∑ j : FourierMomentIndex n, (mixerPairMatrix v i.1 j.1 * conj (mixerPairMatrix v i.2 j.2)) *
    (if j.2 = g j.1 then 1 else 0)) = _
  simp [Fintype.sum_prod_type, mul_ite]

private theorem mixerTwoCopyTensor_fixed_vectors {n : ℕ} (v : LevelMixer n) :
    Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)
        (mixerTwoCopyTensor v.val) (haarIdentityVector n) = haarIdentityVector n ∧
      Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)
        (mixerTwoCopyTensor v.val) (haarSwapVector n) = haarSwapVector n := by
  constructor
  · ext i
    change (mixerTwoCopyTensor v.val *ᵥ fun j => if j.2 = j.1 then 1 else 0) i = _
    calc
      _ = ∑ p, mixerPairMatrix v i.1 p * conj (mixerPairMatrix v i.2 p) :=
        mixerTensor_mulVec_pairIndicator v i id
      _ = _ := mixerPairMatrix_rows v i.1 i.2
  · ext i
    change (mixerTwoCopyTensor v.val *ᵥ fun j => if j.2 = j.1.swap then 1 else 0) i = _
    rw [mixerTensor_mulVec_pairIndicator (g := Prod.swap)]
    simp only [mixerPairMatrix_swap_right, mixerPairMatrix_rows]
    change (if i.2.swap = i.1 then 1 else 0 : ℂ) = if i.2 = i.1.swap then 1 else 0
    have h : i.2.swap = i.1 ↔ i.2 = i.1.swap := by
      constructor <;> intro he <;> simpa using congrArg Prod.swap he
    simp only [h]

private theorem mixerHaarProjection_star (n : ℕ) : (haarPairProjection n)ᴴ = haarPairProjection n := by
  change star (haarPairProjection n) = _
  let T := Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)
  have hH : star (haarPairInvariant n).starProjection = (haarPairInvariant n).starProjection :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (haarPairInvariant n).starProjection_isSymmetric
  exact (map_star T.symm _).symm.trans (congrArg T.symm hH)

private theorem mixerHaarProjection_square (n : ℕ) :
    haarPairProjection n * haarPairProjection n = haarPairProjection n := by
  let T := Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)
  exact (map_mul T.symm _ _).symm.trans
    (congrArg T.symm (haarPairInvariant n).isIdempotentElem_starProjection)

private theorem mixerTwoCopyTensor_mul_projection {n : ℕ} (v : LevelMixer n) :
    mixerTwoCopyTensor v.val * haarPairProjection n = haarPairProjection n := by
  apply Matrix.toEuclideanCLM.injective
  rw [map_mul]
  let T := Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)
  let H := (haarPairInvariant n).starProjection
  have heq : T (haarPairProjection n) = H := StarAlgEquiv.apply_symm_apply _ _
  change T (mixerTwoCopyTensor v.val) * T (haarPairProjection n) = T (haarPairProjection n)
  rw [heq]
  apply ContinuousLinearMap.ext
  intro x
  change T (mixerTwoCopyTensor v.val) (H x) = H x
  have hv : H x ∈ Submodule.span ℂ {haarIdentityVector n, haarSwapVector n} :=
    (haarPairInvariant n).starProjection_apply_mem x
  generalize H x = y at hv ⊢
  obtain ⟨hi, hs⟩ := mixerTwoCopyTensor_fixed_vectors v
  induction hv using Submodule.span_induction with
  | mem y hy =>
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact hi
    · rw [Set.mem_singleton_iff] at hy
      exact hy ▸ hs
  | zero => simp
  | add y z _ _ ih ih' => simp [ih, ih']
  | smul r y _ ih => simp [ih]

private theorem mixerProjection_mul_twoCopyTensor {n : ℕ} (v : LevelMixer n) :
    haarPairProjection n * mixerTwoCopyTensor v.val = haarPairProjection n := by
  have h := congrArg Matrix.conjTranspose (mixerTwoCopyTensor_mul_projection v⁻¹)
  simpa only [Matrix.conjTranspose_mul, mixerHaarProjection_star, Matrix.UnitaryGroup.inv_val,
    Matrix.star_eq_conjTranspose, mixerTwoCopyTensor_conjTranspose,
    Matrix.conjTranspose_conjTranspose] using h

private theorem mixerProjection_mul_haarTwoCopyMoment (n : ℕ) :
    haarPairProjection n * mixerHaarTwoCopyMoment n = haarPairProjection n := by
  let f (u : LevelMixer n) := mixerTwoCopyTensor u.val
  let L := ContinuousLinearMap.mul ℂ (PairMatrix n) (haarPairProjection n)
  change L (∫ u, f u ∂levelMixerHaar n) = _
  have h : Integrable f (levelMixerHaar n) := mixerTwoCopyTensor_integrable n
  rw [← L.integral_comp_comm h]
  have hp (u : LevelMixer n) : L (f u) = haarPairProjection n :=
    mixerProjection_mul_twoCopyTensor u
  simp only [hp, integral_const, probReal_univ, one_smul]

private theorem mixerUniformTwoCopyMoment_mul {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {n : ℕ} (sample : Ω → LevelMixer n) (A B : PairMatrix n)
    (h : ∀ z, mixerTwoCopyTensor (sample z).val * A = B) :
    uniformTwoCopyMoment (fun z => (sample z).val) * A = B := by
  ext i j
  have he (k : FourierMomentIndex n) :
      uniformTwoCopyMoment (fun z => (sample z).val) i k =
        uniformAverage (fun z => mixerTwoCopyTensor (sample z).val i k) := rfl
  calc
    _ = ∑ k, uniformAverage (fun z => mixerTwoCopyTensor (sample z).val i k) * A k j := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => congrArg (fun x => x * A k j) (he k)
    _ = (Fintype.card Ω : ℂ)⁻¹ * ∑ z, (mixerTwoCopyTensor (sample z).val * A) i j := by
      simp only [uniformAverage, Matrix.mul_apply, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    _ = _ := by
      have hc : (Fintype.card Ω : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
      simp [h, nsmul_eq_mul, hc]

set_option maxHeartbeats 500000 in
/-- A finite unitary design with operator distance strictly less than one
from the identity/swap projection determines the exact Haar moment. -/
theorem mixerHaarTwoCopyMoment_eq_projection_of_design {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {n : ℕ} (sample : Ω → LevelMixer n)
    (hgap : ‖uniformTwoCopyMoment (fun z => (sample z).val) - haarPairProjection n‖ < 1) :
    mixerHaarTwoCopyMoment n = haarPairProjection n := by
  let K := uniformTwoCopyMoment (fun z => (sample z).val)
  let H := mixerHaarTwoCopyMoment n
  let P := haarPairProjection n
  have hKH : K * H = H := mixerUniformTwoCopyMoment_mul sample H H fun z =>
    mixerHaarTwoCopyMoment_fixed n (sample z)
  have hKP : K * P = P := mixerUniformTwoCopyMoment_mul sample P P fun z =>
    mixerTwoCopyTensor_mul_projection (sample z)
  have hPH : P * H = P := mixerProjection_mul_haarTwoCopyMoment n
  have hPP : P * P = P := mixerHaarProjection_square n
  have heq : (K - P) * (H - P) = H - P := by
    rw [sub_mul, mul_sub, mul_sub, hKH, hKP, hPH, hPP, sub_self, sub_zero]
  change H = P
  by_contra hne
  have hnpos : 0 < ‖H - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hbound : ‖H - P‖ ≤ ‖K - P‖ * ‖H - P‖ := calc
    _ = ‖(K - P) * (H - P)‖ := congrArg norm heq.symm
    _ ≤ _ := norm_mul_le _ _
  have hgap' : ‖K - P‖ < 1 := hgap
  exact (not_lt_of_ge hbound) (by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hgap' hnpos)

private theorem mixerFourierChirpLayer_unitary {n m s : ℕ} (a : Fin 4 → Fin m) :
    fourierChirpLayer n s a ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  unfold fourierChirpLayer
  apply (Matrix.unitaryGroup (Fin n) ℂ).mul_mem (fourier_unitary n)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have hcis (x : ℝ) : ‖cis x‖ = 1 := by simp [cis, Complex.norm_exp, Complex.mul_re]
  have hc (r : Fin n) : ‖chirp s a (r.val + 1)‖ = 1 := hcis _
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hc]
  · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, h]

private def mixerThreeChirpSample {n m s : ℕ} (a : Fin 3 → Fin 4 → Fin m) : LevelMixer n :=
  ⟨threeFourierChirpLayers n s a, by
    unfold threeFourierChirpLayers
    exact (Matrix.unitaryGroup (Fin n) ℂ).mul_mem
      ((Matrix.unitaryGroup (Fin n) ℂ).mul_mem
        (mixerFourierChirpLayer_unitary (a 2)) (mixerFourierChirpLayer_unitary (a 1)))
      (mixerFourierChirpLayer_unitary (a 0))⟩

/-- At ordinary levels of dimension above four, the three-layer Fourier/chirp estimate
identifies the exact Haar two-copy projection. The averaging measure in this conclusion
remains normalized Haar. -/
theorem mixerHaarTwoCopyMoment_eq_projection {n : ℕ} (hn : 4 < n) :
    mixerHaarTwoCopyMoment n = haarPairProjection n := by
  let : NeZero (n ^ 2) := ⟨pow_ne_zero _ (by omega)⟩
  apply mixerHaarTwoCopyMoment_eq_projection_of_design
    (mixerThreeChirpSample (n := n) (m := n ^ 2) (s := 0))
  have hgap := threeFourierChirpLayers_haar_gap (s := 0) (m := n ^ 2)
    (show 2 ≤ n by omega) (le_rfl : n ^ 2 ≤ n ^ 2)
  have hlt : 4 / (n : ℝ) < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ))).2
    simpa only [one_mul] using (show (4 : ℝ) < n by exact_mod_cast hn)
  exact hgap.trans_lt hlt


private def mixerPermutationTwoCopy {n : ℕ} (π : Equiv.Perm (Fin n)) : LevelMixer n := by
  refine ⟨π.permMatrix ℂ, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  simp

private abbrev mixerMomentPermutation {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (FourierMomentIndex n) :=
  (π.prodCongr π).prodCongr (π.prodCongr π)

private theorem mixerTwoCopyTensor_permMatrix {n : ℕ} (π : Equiv.Perm (Fin n)) :
    mixerTwoCopyTensor (π.permMatrix ℂ) =
      (mixerMomentPermutation π).permMatrix ℂ := by
  ext i j
  rcases i with ⟨⟨i₁, i₂⟩, i₃, i₄⟩
  rcases j with ⟨⟨j₁, j₂⟩, j₃, j₄⟩
  simp only [mixerTwoCopyTensor, Matrix.kronecker_apply, Matrix.map_apply, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, mixerMomentPermutation, Equiv.prodCongr_apply]
  by_cases h₁ : π i₁ = j₁ <;> by_cases h₂ : π i₂ = j₂ <;>
    by_cases h₃ : π i₃ = j₃ <;> by_cases h₄ : π i₄ = j₄ <;> simp_all

private theorem mixerPair_perm_exists {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ π : Equiv.Perm (Fin n), π a = c ∧ π b = d := by
  let pair (x y : Fin n) (i : Fin 2) := if i = 0 then x else y
  have hinj (x y : Fin n) (hxy : x ≠ y) : Function.Injective (pair x y) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pair]
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (pair a b) (pair c d) (hinj a b hab) (hinj c d hcd)
  exact ⟨π, by simpa [pair] using hπ 0, by simpa [pair] using hπ 1⟩

private theorem mixerHaarTwoCopyMoment_supported {n : ℕ} (hn : 2 ≤ n) :
    unorderedPairProjection n * mixerHaarTwoCopyMoment n = mixerHaarTwoCopyMoment n := by
  let H := mixerHaarTwoCopyMoment n
  let v : LevelMixer n := ⟨Matrix.of (Driven.fourier n), fourier_unitary n⟩
  let : NeZero (n ^ 2) := ⟨pow_ne_zero _ (by omega)⟩
  let sample (a : Fin 4 → Fin (n ^ 2)) : LevelMixer n :=
    ⟨fourierChirpLayer n 0 a, mixerFourierChirpLayer_unitary a⟩
  have h := mixerUniformTwoCopyMoment_mul sample H H fun a => mixerHaarTwoCopyMoment_fixed n (sample a)
  change uniformTwoCopyMoment (fourierChirpLayer n 0 (m := n ^ 2)) * H = H at h
  rw [fourierChirpLayer_twoCopyMoment le_rfl, fourierPairKernel_eq_tensor_mul_projection, mul_assoc] at h
  have hf : fourierTensor n * H = H := mixerHaarTwoCopyMoment_fixed n v
  have hinv : mixerTwoCopyTensor (v⁻¹).val * fourierTensor n = 1 := by
    change mixerTwoCopyTensor (v⁻¹).val * mixerTwoCopyTensor v.val = 1
    rw [← mixerTwoCopyTensor_mul, ← Matrix.UnitaryGroup.mul_val, inv_mul_cancel]
    simp [mixerTwoCopyTensor, Matrix.map_one]
  calc
    _ = (mixerTwoCopyTensor (v⁻¹).val * fourierTensor n) *
        (unorderedPairProjection n * H) := by rw [hinv, one_mul]
    _ = _ := by rw [mul_assoc, h, ← hf, ← mul_assoc, hinv, one_mul]

set_option maxHeartbeats 1000000 in
/-- The normalized Haar fourth-entry moment is the identity/swap projection
in every dimension at least two. -/
theorem mixerHaarTwoCopyMoment_eq_projection_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    mixerHaarTwoCopyMoment n = haarPairProjection n := by
  let H := mixerHaarTwoCopyMoment n
  let P := haarPairProjection n
  have hPH : P * H = P := mixerProjection_mul_haarTwoCopyMoment n
  have hPH' : P * H = H := by
    ext i j
    let x (k : FourierMomentIndex n) := H k j
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
    let c₁ := x ((a, b), (a, b))
    let c₂ := x ((a, b), (b, a))
    let c₀ := x ((a, a), (a, a))
    have hperm (π : Equiv.Perm (Fin n)) (k : FourierMomentIndex n) :
        x (((π.prodCongr π).prodCongr (π.prodCongr π)) k) = x k := by
      have h := mixerHaarTwoCopyMoment_fixed n (mixerPermutationTwoCopy π)
      change mixerTwoCopyTensor (π.permMatrix ℂ) * H = H at h
      rw [mixerTwoCopyTensor_permMatrix] at h
      have hc := congrArg (fun M : PairMatrix n => M k j) h
      change (((mixerMomentPermutation π).permMatrix ℂ) *ᵥ x) k = x k at hc
      simpa only [Matrix.permMatrix_mulVec, Function.comp_apply] using hc
    have hs (k : FourierMomentIndex n) (h : ¬ (k.1 = k.2 ∨ k.1 = k.2.swap)) : x k = 0 := by
      have hs := congrArg (fun M : PairMatrix n => M k j) (mixerHaarTwoCopyMoment_supported hn)
      simpa [x, H, unorderedPairProjection, Matrix.diagonal_mul, h] using hs.symm
    let y := c₁ • haarIdentityVector n + c₂ • haarSwapVector n
    let X : EuclideanSpace ℂ (FourierMomentIndex n) := WithLp.toLp 2 x
    let T := Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)
    have hdiff (k : FourierMomentIndex n) :
        (X - y).ofLp k = if k.2 = k.1 ∧ k.1.1 = k.1.2 then c₀ - (c₁ + c₂) else 0 := by
      rcases k with ⟨⟨u, v⟩, w, t⟩
      by_cases huv : u = v
      · subst v
        by_cases hw : (w, t) = (u, u)
        · rcases Prod.mk.inj hw with ⟨rfl, rfl⟩
          have he := hperm (Equiv.swap a t) ((a, a), (a, a))
          have hz : x ((t, t), (t, t)) = c₀ := by simpa [c₀] using he
          simp [X, y, haarIdentityVector, haarSwapVector, hz]
        · have hz := hs ((u, u), (w, t)) (by simpa [Prod.ext_iff, eq_comm, and_comm] using hw)
          simp [X, y, haarIdentityVector, haarSwapVector, hw, hz]
      · obtain ⟨π, hπ₁, hπ₂⟩ := mixerPair_perm_exists hab huv
        by_cases hw : (w, t) = (u, v)
        · obtain ⟨hw₁, hw₂⟩ := Prod.mk.inj hw
          subst w
          subst t
          have h := hperm π ((a, b), (a, b))
          have hz : x ((u, v), (u, v)) = c₁ := by simpa [c₁, hπ₁, hπ₂] using h
          simp [X, y, haarIdentityVector, haarSwapVector, huv, Ne.symm huv, hz]
        · by_cases ht : (w, t) = (v, u)
          · obtain ⟨ht₁, ht₂⟩ := Prod.mk.inj ht
            subst w
            subst t
            have h := hperm π ((a, b), (b, a))
            have hz : x ((u, v), (v, u)) = c₂ := by simpa [c₂, hπ₁, hπ₂] using h
            simp [X, y, haarIdentityVector, haarSwapVector, huv, Ne.symm huv, hz]
          · have hz := hs ((u, v), (w, t)) (by simpa [Prod.ext_iff, eq_comm, and_comm] using And.intro hw ht)
            simp [X, y, haarIdentityVector, haarSwapVector, hw, ht, hz]
    have hfix : T (fourierTensor n) (X - y) = X - y := by
      let v : LevelMixer n := ⟨Matrix.of (Driven.fourier n), fourier_unitary n⟩
      have h := mixerHaarTwoCopyMoment_fixed n v
      change fourierTensor n * H = H at h
      have hx : T (fourierTensor n) X = X := by
        ext k
        exact congrArg (fun M : PairMatrix n => M k j) h
      obtain ⟨hI, hS⟩ := fourierTensor_fixed_vectors n
      simp [y, hx, hI, hS, T]
    let r := c₀ - (c₁ + c₂)
    have hr : r = 0 := by
      have h := congrArg (fun V : EuclideanSpace ℂ (FourierMomentIndex n) => V.ofLp ((a, a), (a, a))) hfix
      change (∑ k, fourierTensor n ((a, a), (a, a)) k * (X - y).ofLp k) = _ at h
      rw [hdiff] at h
      simp only [and_self, ite_true] at h
      rw [Fintype.sum_prod_type] at h
      have hsum (p : FourierPairIndex n) :
          (∑ q : FourierPairIndex n, fourierTensor n ((a, a), (a, a)) (p, q) * (X - y).ofLp (p, q)) =
            if p.1 = p.2 then fourierTensor n ((a, a), (a, a)) (p, p) * r else 0 := by
        simp_rw [hdiff]
        by_cases hp : p.1 = p.2 <;> simp [hp, mul_ite, r]
      simp_rw [hsum] at h
      have hco (p : FourierPairIndex n) :
          fourierTensor n ((a, a), (a, a)) (p, p) = (n : ℂ)⁻¹ ^ 2 :=
        (fourierTensor_same_orientation (a, a) p).1
      simp [hco, Fintype.sum_prod_type, nsmul_eq_mul] at h
      have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn₁ : (n : ℂ) ≠ 1 := by exact_mod_cast (show n ≠ 1 by omega)
      have hscale : (n : ℂ) * ((n : ℂ) ^ 2)⁻¹ = (n : ℂ)⁻¹ := by field_simp
      change (n : ℂ) * (((n : ℂ) ^ 2)⁻¹ * r) = r at h
      rw [← mul_assoc, hscale] at h
      have h' := congrArg (fun z : ℂ => (n : ℂ) * z) h
      change (n : ℂ) * ((n : ℂ)⁻¹ * r) = (n : ℂ) * r at h'
      rw [← mul_assoc, mul_inv_cancel₀ hn₀, one_mul] at h'
      exact (mul_eq_zero.mp (show ((n : ℂ) - 1) * r = 0 by linear_combination -h')).resolve_left (sub_ne_zero.mpr hn₁)
    have hX : X = y := by
      apply sub_eq_zero.mp
      ext k
      have hz : c₀ - (c₁ + c₂) = 0 := hr
      simp [hdiff, hz]
    have hmem : X ∈ haarPairInvariant n := by
      rw [hX]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hProj : T P X = X := by
      rw [show T P = (haarPairInvariant n).starProjection from StarAlgEquiv.apply_symm_apply _ _]
      exact Submodule.starProjection_eq_self_iff.mpr hmem
    exact congrArg (fun V : EuclideanSpace ℂ (FourierMomentIndex n) => V.ofLp i) hProj
  exact hPH'.symm.trans hPH


private abbrev PairSpace (n : ℕ) := EuclideanSpace ℂ (FourierMomentIndex n)

private def mixerTensorApply {n : ℕ} (x : PairSpace n) : PairMatrix n →L[ℂ] PairSpace n :=
  let T := Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ)
  let L : PairMatrix n →ₗ[ℂ] PairSpace n :=
    (ContinuousLinearMap.apply ℂ (PairSpace n) x).toLinearMap.comp T.toAlgEquiv.toLinearEquiv.toLinearMap
  L.mkContinuous ‖x‖ fun A => by
    change ‖T A x‖ ≤ ‖x‖ * ‖A‖
    have hnorm : ‖T A‖ = ‖A‖ := (Matrix.l2_opNorm_toEuclideanCLM A).symm
    exact ((T A).le_opNorm x).trans_eq (by rw [hnorm, mul_comm])

private theorem mixerTensorApply_sandwich {n : ℕ} (v : LevelMixer n)
    (F : Matrix (FourierPairIndex n) (FourierPairIndex n) ℂ) :
    mixerTensorApply (WithLp.toLp 2 Fᵀ.vec) (mixerTwoCopyTensor v.val) =
      WithLp.toLp 2 (mixerPairMatrix v * F * (mixerPairMatrix v)ᴴ)ᵀ.vec := by
  ext i
  change ((mixerPairMatrix v ⊗ₖ (mixerPairMatrix v).map (starRingEnd ℂ)) *ᵥ Fᵀ.vec) i =
    ((mixerPairMatrix v * F * (mixerPairMatrix v)ᴴ)ᵀ.vec) i
  rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_mul,
    Matrix.conjTranspose_transpose, Matrix.transpose_mul, Matrix.mul_assoc]
  rfl

private theorem mixerTensorApply_effect {n : ℕ} (F G : Matrix (Fin n) (Fin n) ℂ)
    (u : LevelMixer n) :
    mixerTensorApply (WithLp.toLp 2 (F ⊗ₖ G)ᵀ.vec) (mixerTwoCopyTensor (u⁻¹).val) =
      WithLp.toLp 2 ((u.valᴴ * F * u.val) ⊗ₖ (u.valᴴ * G * u.val))ᵀ.vec := by
  rw [mixerTensorApply_sandwich]
  simp only [mixerPairMatrix, Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_kronecker_mul]

/-- The vectorized Haar two-copy twirl of two matrix factors projects their
tensor product onto the identity and swap vectors. -/
theorem mixerHaarTwoCopyTensor_eq_projection {n : ℕ} (hn : 2 ≤ n)
    (F G : Matrix (Fin n) (Fin n) ℂ) :
    (∫ u : LevelMixer n,
      WithLp.toLp 2 ((u.valᴴ * F * u.val) ⊗ₖ (u.valᴴ * G * u.val))ᵀ.vec ∂levelMixerHaar n) =
      (haarPairInvariant n).starProjection (WithLp.toLp 2 (F ⊗ₖ G)ᵀ.vec) := by
  let x : PairSpace n := WithLp.toLp 2 (F ⊗ₖ G)ᵀ.vec
  let f (v : LevelMixer n) := mixerTensorApply x (mixerTwoCopyTensor v.val)
  have hp (u : LevelMixer n) : f u⁻¹ =
      WithLp.toLp 2 ((u.valᴴ * F * u.val) ⊗ₖ (u.valᴴ * G * u.val))ᵀ.vec := by
    exact mixerTensorApply_effect F G u
  simp_rw [← hp]
  rw [levelMixerHaar_integral_inv n f
    ((mixerTensorApply x).continuous.comp (mixerTwoCopyTensor_continuous n))]
  change (∫ u : LevelMixer n,
    mixerTensorApply x (mixerTwoCopyTensor u.val) ∂levelMixerHaar n) = _
  rw [(mixerTensorApply x).integral_comp_comm (mixerTwoCopyTensor_integrable n)]
  change mixerTensorApply x (mixerHaarTwoCopyMoment n) = _
  rw [mixerHaarTwoCopyMoment_eq_projection_of_two_le hn]
  change Matrix.toEuclideanCLM (n := FourierMomentIndex n) (𝕜 := ℂ) (haarPairProjection n) x = _
  rw [haarPairProjection, StarAlgEquiv.apply_symm_apply]


/-- The vectorized Haar two-copy twirl of a tensor-square effect. -/
theorem mixerHaarTwoCopyEffect_eq_projection {n : ℕ} (hn : 2 ≤ n)
    (F : Matrix (Fin n) (Fin n) ℂ) :
    (∫ u : LevelMixer n,
      WithLp.toLp 2 ((u.valᴴ * F * u.val) ⊗ₖ (u.valᴴ * F * u.val))ᵀ.vec ∂levelMixerHaar n) =
      (haarPairInvariant n).starProjection (WithLp.toLp 2 (F ⊗ₖ F)ᵀ.vec) :=
  mixerHaarTwoCopyTensor_eq_projection hn F F


open scoped InnerProductSpace

private theorem mixerPairInner_indicator {n : ℕ}
    (g : FourierPairIndex n → FourierPairIndex n) (y : PairSpace n) :
    ⟪WithLp.toLp 2 (fun i : FourierMomentIndex n => if i.2 = g i.1 then 1 else 0),
      y⟫_ℂ = ∑ p, y.ofLp (p, g p) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [Pi.star_apply, apply_ite star, mul_ite]

private theorem mixerPairInner_identity_identity (n : ℕ) :
    ⟪haarIdentityVector n, haarIdentityVector n⟫_ℂ = (n : ℂ) ^ 2 := by
  rw [show haarIdentityVector n = WithLp.toLp 2 (fun i : FourierMomentIndex n =>
    if i.2 = id i.1 then 1 else 0) from rfl, mixerPairInner_indicator]
  simp [Fintype.card_prod, pow_two]

private theorem mixerPairInner_swap_swap (n : ℕ) :
    ⟪haarSwapVector n, haarSwapVector n⟫_ℂ = (n : ℂ) ^ 2 := by
  rw [haarSwapVector, mixerPairInner_indicator]
  simp [Fintype.card_prod, pow_two]

private theorem mixerPairInner_identity_swap (n : ℕ) :
    ⟪haarIdentityVector n, haarSwapVector n⟫_ℂ = (n : ℂ) := by
  rw [show haarIdentityVector n = WithLp.toLp 2 (fun i : FourierMomentIndex n =>
    if i.2 = id i.1 then 1 else 0) from rfl, mixerPairInner_indicator]
  have heq (i j : Fin n) : (i, j) = (j, i) ↔ j = i := by
    simp only [Prod.mk.injEq]
    exact ⟨And.right, fun h => ⟨h.symm, h⟩⟩
  change (∑ p : FourierPairIndex n, (if p = p.swap then 1 else 0 : ℂ)) = _
  rw [Fintype.sum_prod_type]
  simp [heq]

private theorem mixerPairInner_swap_identity (n : ℕ) :
    ⟪haarSwapVector n, haarIdentityVector n⟫_ℂ = (n : ℂ) := by
  rw [← inner_conj_symm, mixerPairInner_identity_swap]
  simp

private theorem mixerPairInner_tensor_identity {n : ℕ} (F G : Matrix (Fin n) (Fin n) ℂ) :
    ⟪haarIdentityVector n, WithLp.toLp 2 (F ⊗ₖ G)ᵀ.vec⟫_ℂ = Matrix.trace F * Matrix.trace G := by
  rw [show haarIdentityVector n = WithLp.toLp 2 (fun i : FourierMomentIndex n =>
    if i.2 = id i.1 then 1 else 0) from rfl, mixerPairInner_indicator]
  change (∑ p, (F ⊗ₖ G) p p) = _
  change Matrix.trace (F ⊗ₖ G) = _
  rw [Matrix.trace_kronecker]

private theorem mixerPairInner_tensor_swap {n : ℕ} (F G : Matrix (Fin n) (Fin n) ℂ) :
    ⟪haarSwapVector n, WithLp.toLp 2 (F ⊗ₖ G)ᵀ.vec⟫_ℂ = Matrix.trace (F * G) := by
  rw [haarSwapVector, mixerPairInner_indicator]
  change (∑ p, (F ⊗ₖ G) p p.swap) = _
  rw [Matrix.trace, Fintype.sum_prod_type]
  rfl

/-- The identity and swap coefficients of the projected tensor,
with the two ordinary traces left explicit. -/
theorem mixerProjectedTensor_coefficients {n : ℕ} (hn : 2 ≤ n)
    (F G : Matrix (Fin n) (Fin n) ℂ) :
    let d : ℂ := n
    let tr := Matrix.trace F * Matrix.trace G
    let tr₂ := Matrix.trace (F * G)
    let a := (d * tr - tr₂) / (d * (d ^ 2 - 1))
    let b := (d * tr₂ - tr) / (d * (d ^ 2 - 1))
    (haarPairInvariant n).starProjection (WithLp.toLp 2 (F ⊗ₖ G)ᵀ.vec) =
      a • haarIdentityVector n + b • haarSwapVector n := by
  let d : ℂ := n
  let X := Matrix.trace F * Matrix.trace G
  let Y := Matrix.trace (F * G)
  let a := (d * X - Y) / (d * (d ^ 2 - 1))
  let b := (d * Y - X) / (d * (d ^ 2 - 1))
  let x : PairSpace n := WithLp.toLp 2 (F ⊗ₖ G)ᵀ.vec
  let y : PairSpace n := a • haarIdentityVector n + b • haarSwapVector n
  change (haarPairInvariant n).starProjection x = y
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd₂ : d ^ 2 - 1 ≠ 0 := by
    change (n : ℂ) ^ 2 - 1 ≠ 0
    rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_sub (show 1 ≤ n ^ 2 by nlinarith)]
    have hpow : 1 < n ^ 2 := by nlinarith
    exact Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hpow)
  have hI : ⟪haarIdentityVector n, x - y⟫_ℂ = 0 := by
    rw [inner_sub_right]
    rw [show ⟪haarIdentityVector n, x⟫_ℂ = X from mixerPairInner_tensor_identity F G]
    simp only [y, inner_add_right, inner_smul_right, mixerPairInner_identity_identity,
      mixerPairInner_identity_swap]
    change X - (a * d ^ 2 + b * d) = 0
    dsimp [a, b]
    field_simp [hd, hd₂]
    ring
  have hS : ⟪haarSwapVector n, x - y⟫_ℂ = 0 := by
    rw [inner_sub_right]
    rw [show ⟪haarSwapVector n, x⟫_ℂ = Y from mixerPairInner_tensor_swap F G]
    simp only [y, inner_add_right, inner_smul_right, mixerPairInner_swap_swap,
      mixerPairInner_swap_identity]
    change Y - (a * d + b * d ^ 2) = 0
    dsimp [a, b]
    field_simp [hd, hd₂]
    ring
  apply (haarPairInvariant n).eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩
  · intro w hw
    change w ∈ Submodule.span ℂ {haarIdentityVector n, haarSwapVector n} at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact inner_eq_zero_symm.mp hI
      · rw [Set.mem_singleton_iff] at hw
        exact hw ▸ inner_eq_zero_symm.mp hS
    | zero => simp
    | add u v _ _ hu hv => simp [inner_add_right, hu, hv]
    | smul r u _ hu => simp [inner_smul_right, hu]


/-- The identity and swap coefficients for a tensor-square effect. -/
theorem mixerProjectedTensorSquare_coefficients {n : ℕ} (hn : 2 ≤ n)
    (F : Matrix (Fin n) (Fin n) ℂ) :
    let d : ℂ := n
    let tr := Matrix.trace F
    let tr₂ := Matrix.trace (F * F)
    let a := (d * tr ^ 2 - tr₂) / (d * (d ^ 2 - 1))
    let b := (d * tr₂ - tr ^ 2) / (d * (d ^ 2 - 1))
    (haarPairInvariant n).starProjection (WithLp.toLp 2 (F ⊗ₖ F)ᵀ.vec) =
      a • haarIdentityVector n + b • haarSwapVector n := by
  simpa only [pow_two (Matrix.trace F)] using mixerProjectedTensor_coefficients hn F F


private def mixerPairVectorize {n : ℕ}
    (A : Matrix (FourierPairIndex n) (FourierPairIndex n) ℂ) : PairSpace n :=
  WithLp.toLp 2 Aᵀ.vec

private theorem mixerPairVectorize_inner {n : ℕ}
    (A B : Matrix (FourierPairIndex n) (FourierPairIndex n) ℂ) :
    ⟪mixerPairVectorize Aᴴ, mixerPairVectorize B⟫_ℂ = Matrix.trace (B * A) := by
  rw [mixerPairVectorize, mixerPairVectorize, EuclideanSpace.inner_toLp_toLp, dotProduct,
    Fintype.sum_prod_type]
  simp only [Matrix.vec, Matrix.transpose_apply, Pi.star_apply, Matrix.conjTranspose_apply,
    star_star, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

private theorem mixerPairVectorize_tensor_inner_identity {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) :
    ⟪mixerPairVectorize (ρ ⊗ₖ ρ)ᴴ, haarIdentityVector n⟫_ℂ = Matrix.trace ρ ^ 2 := by
  rw [← inner_conj_symm]
  change star ⟪haarIdentityVector n, WithLp.toLp 2 ((ρ ⊗ₖ ρ)ᴴ)ᵀ.vec⟫_ℂ = _
  rw [Matrix.conjTranspose_kronecker, mixerPairInner_tensor_identity, Matrix.trace_conjTranspose]
  simp [pow_two]

private theorem mixerPairVectorize_tensor_inner_swap {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) :
    ⟪mixerPairVectorize (ρ ⊗ₖ ρ)ᴴ, haarSwapVector n⟫_ℂ = Matrix.trace (ρ * ρ) := by
  rw [← inner_conj_symm]
  change star ⟪haarSwapVector n, WithLp.toLp 2 ((ρ ⊗ₖ ρ)ᴴ)ᵀ.vec⟫_ℂ = _
  rw [Matrix.conjTranspose_kronecker, mixerPairInner_tensor_swap,
    ← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose]
  simp

/-- The exact two-copy moment of a quadratic trace test on one Haar mixer.
The test can use any fixed input matrix, including a mixed density. -/
theorem mixerHaarTraceSquare_exact {n : ℕ} (hn : 2 ≤ n)
    (F ρ : Matrix (Fin n) (Fin n) ℂ) :
    let d : ℂ := n
    let tr := Matrix.trace F
    let tr₂ := Matrix.trace (F * F)
    let a := (d * tr ^ 2 - tr₂) / (d * (d ^ 2 - 1))
    let b := (d * tr₂ - tr ^ 2) / (d * (d ^ 2 - 1))
    (∫ u : LevelMixer n, Matrix.trace (u.valᴴ * F * u.val * ρ) ^ 2 ∂levelMixerHaar n) =
      a * Matrix.trace ρ ^ 2 + b * Matrix.trace (ρ * ρ) := by
  let L := innerSL ℂ (mixerPairVectorize (ρ ⊗ₖ ρ)ᴴ)
  let v (u : LevelMixer n) :=
    mixerPairVectorize ((u.valᴴ * F * u.val) ⊗ₖ (u.valᴴ * F * u.val))
  have hv (u) : v u =
      mixerTensorApply (WithLp.toLp 2 (F ⊗ₖ F)ᵀ.vec) (mixerTwoCopyTensor (u⁻¹).val) :=
    (mixerTensorApply_effect F F u).symm
  have hc : Continuous v := by
    rw [funext hv]
    exact (mixerTensorApply _).continuous.comp
      ((mixerTwoCopyTensor_continuous n).comp continuous_inv)
  have hint : Integrable v (levelMixerHaar n) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (u) : L (v u) = Matrix.trace (u.valᴴ * F * u.val * ρ) ^ 2 := by
    change ⟪mixerPairVectorize (ρ ⊗ₖ ρ)ᴴ,
      mixerPairVectorize ((u.valᴴ * F * u.val) ⊗ₖ (u.valᴴ * F * u.val))⟫_ℂ = _
    rw [mixerPairVectorize_inner, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, pow_two]
  simp_rw [← he]
  rw [L.integral_comp_comm hint]
  change L (∫ u : LevelMixer n,
    WithLp.toLp 2 ((u.valᴴ * F * u.val) ⊗ₖ (u.valᴴ * F * u.val))ᵀ.vec ∂levelMixerHaar n) = _
  rw [mixerHaarTwoCopyEffect_eq_projection hn, mixerProjectedTensorSquare_coefficients (by omega)]
  simp only [L, innerSL_apply_apply, inner_add_right, inner_smul_right,
    mixerPairVectorize_tensor_inner_identity, mixerPairVectorize_tensor_inner_swap]

end Projection

section WordMoments

open scoped Matrix.Norms.Frobenius

private local instance mixerMatrixContinuousENorm (n : ℕ) :
    ContinuousENorm (Matrix (Fin n) (Fin n) ℂ) :=
  SeminormedAddGroup.toContinuousENorm

private theorem mixerEffect_continuous {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (fun u : LevelMixer n => u.valᴴ * F * u.val) :=
  (continuous_subtype_val.matrix_conjTranspose.mul continuous_const).mul continuous_subtype_val

/-- The Haar mean of a fixed input and an effect uses the same trace
normalization as the numerical word probabilities. -/
theorem mixerHaarTrace_mean {n : ℕ} (F ρ : Matrix (Fin n) (Fin n) ℂ) :
    (∫ u : LevelMixer n, Matrix.trace (u.valᴴ * F * u.val * ρ) ∂levelMixerHaar n) =
      (Matrix.trace F / (n : ℂ)) * Matrix.trace ρ := by
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
    ⟨(Matrix.traceLinearMap (Fin n) ℂ ℂ).comp (LinearMap.mulRight ℂ ρ),
      (continuous_id.mul continuous_const).matrix_trace⟩
  let f (u : LevelMixer n) := u.valᴴ * F * u.val
  have hf : Integrable f (levelMixerHaar n) :=
    (mixerEffect_continuous F).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ = ∫ u, L (f u) ∂levelMixerHaar n := rfl
    _ = L (∫ u, f u ∂levelMixerHaar n) := L.integral_comp_comm hf
    _ = L ((Matrix.trace F / (n : ℂ)) • 1) := congrArg L (levelMixerHaar_average_effect F)
    _ = _ := by
      change Matrix.trace (((Matrix.trace F / (n : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) * ρ) = _
      rw [Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul]

/-- The exact trace-square formula with the normalized traces in Volume V. -/
theorem mixerHaarTraceSquare_normalized {n : ℕ} (hn : 2 ≤ n)
    (F ρ : Matrix (Fin n) (Fin n) ℂ) {p f : ℂ}
    (hp : Matrix.trace F = (n : ℂ) * p) (hf : Matrix.trace (F * F) = (n : ℂ) * f) :
    let d : ℂ := n
    (∫ u : LevelMixer n, Matrix.trace (u.valᴴ * F * u.val * ρ) ^ 2 ∂levelMixerHaar n) =
      (d ^ 2 * p ^ 2 - f) / (d ^ 2 - 1) * Matrix.trace ρ ^ 2 +
        d * (f - p ^ 2) / (d ^ 2 - 1) * Matrix.trace (ρ * ρ) := by
  have hd : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd₂ : (n : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_sub (show 1 ≤ n ^ 2 by nlinarith)]
    exact Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (by nlinarith))
  dsimp only
  rw [mixerHaarTraceSquare_exact hn, hp, hf]
  field_simp [hd, hd₂]

private theorem mixerHaarTrace_real {n : ℕ} {F ρ : Matrix (Fin n) (Fin n) ℂ}
    (hF : F.IsHermitian) (hρ : ρ.IsHermitian) (u : LevelMixer n) :
    ((Matrix.trace (u.valᴴ * F * u.val * ρ)).re : ℂ) =
      Matrix.trace (u.valᴴ * F * u.val * ρ) := by
  apply Complex.conj_eq_iff_re.mp
  change star (Matrix.trace (u.valᴴ * F * u.val * ρ)) = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hF.eq, hρ.eq]
  rw [← mul_assoc u.valᴴ F u.val, Matrix.trace_mul_comm]

/-- The one-word variance needed for strict descent at ordinary late
levels. The hypotheses about `p`, `f` and purity are the trace bounds for
a positive contraction and a normalized input density. -/
theorem mixerHaarWordSecondMoment_le {n : ℕ} (hn : 2 ≤ n) (F ρ : Matrix (Fin n) (Fin n) ℂ)
    (hF : F.IsHermitian) (hρ : ρ.IsHermitian) {p f purity : ℝ}
    (hρTrace : Matrix.trace ρ = 1) (hρPurity : Matrix.trace (ρ * ρ) = (purity : ℂ))
    (hpTrace : Matrix.trace F = (n : ℂ) * (p : ℂ))
    (hfTrace : Matrix.trace (F * F) = (n : ℂ) * (f : ℂ))
    (hp : 0 ≤ p) (hvariance : p ^ 2 ≤ f) (hcontract : f ≤ p)
    (htrace : f ≤ (n : ℝ) * p ^ 2) (hpurity : purity ≤ 1) :
    (∫ u : LevelMixer n,
      ((Matrix.trace (u.valᴴ * F * u.val * ρ)).re - p) ^ 2 ∂levelMixerHaar n) ≤
        2 * p / (n : ℝ) := by
  let test (u : LevelMixer n) := (Matrix.trace (u.valᴴ * F * u.val * ρ)).re
  have hc : Continuous test :=
    Complex.continuous_re.comp ((mixerEffect_continuous F).mul continuous_const).matrix_trace
  have htest : MemLp test 2 (levelMixerHaar n) :=
    hc.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hcast (u) : (test u : ℂ) = Matrix.trace (u.valᴴ * F * u.val * ρ) :=
    mixerHaarTrace_real hF hρ u
  have hmean : (∫ u, test u ∂levelMixerHaar n) = p := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp_rw [hcast]
    rw [mixerHaarTrace_mean, hpTrace, hρTrace, mul_one]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))
  have hraw : (∫ u, test u ^ 2 ∂levelMixerHaar n) =
      ((n : ℝ) ^ 2 * p ^ 2 - f) / ((n : ℝ) ^ 2 - 1) +
         (n : ℝ) * (f - p ^ 2) / ((n : ℝ) ^ 2 - 1) * purity := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    push_cast
    simp_rw [hcast]
    rw [mixerHaarTraceSquare_normalized hn F ρ hpTrace hfTrace, hρTrace, hρPurity]
    simp
  exact mixerWordSecondMoment_le_of_twirl htest (by exact_mod_cast (show 2 ≤ n by omega))
    hp hvariance hcontract htrace hpurity hmean hraw.le

end WordMoments

end QG.Scalar.Microscopic
