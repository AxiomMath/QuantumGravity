import QG.Scalar.BlackHoles.Records.Histories.ChirpPair
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The fourth entry moment of the three independent layers at one driven port. -/

noncomputable section
open scoped Classical ComplexConjugate Kronecker

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven

private def twoCopyMatrix {ι : Type*} (A : Matrix ι ι ℂ) :
    Matrix ((ι × ι) × (ι × ι)) ((ι × ι) × (ι × ι)) ℂ :=
  (A ⊗ₖ A) ⊗ₖ (A ⊗ₖ A).map (starRingEnd ℂ)

private theorem twoCopyMatrix_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    twoCopyMatrix (A * B) = twoCopyMatrix A * twoCopyMatrix B := by
  simp only [twoCopyMatrix, Matrix.mul_kronecker_mul, Matrix.map_mul]

/-- The fourth entry moments as a matrix on two ordinary and two conjugate indices. -/
def uniformTwoCopyMoment {α ι : Type*} [Fintype α] (X : α → Matrix ι ι ℂ) :
    Matrix ((ι × ι) × (ι × ι)) ((ι × ι) × (ι × ι)) ℂ :=
  fun i j => uniformTwoCopyEntryCorrelation X i.1.1 i.1.2 i.2.1 i.2.2 j.1.1 j.1.2 j.2.1 j.2.2

private theorem uniformTwoCopyMoment_apply {α ι : Type*} [Fintype α] (X : α → Matrix ι ι ℂ)
    (i j : (ι × ι) × (ι × ι)) :
    uniformTwoCopyMoment X i j = uniformAverage (fun a => twoCopyMatrix (X a) i j) := rfl

private theorem uniformAverage_sum_pair {α κ : Type*} [Fintype α] [Fintype κ] (f : α → κ → ℂ) :
    uniformAverage (fun a => ∑ k, f a k) = ∑ k, uniformAverage (fun a => f a k) := by
  unfold uniformAverage
  rw [Finset.sum_comm, Finset.mul_sum]

private theorem uniformAverage_prod_pair {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℂ) (g : β → ℂ) :
    uniformAverage (fun p : α × β => f p.1 * g p.2) = uniformAverage f * uniformAverage g := by
  simp only [uniformAverage, Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
    ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private theorem uniformTwoCopyMoment_equiv {α β ι : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (X : β → Matrix ι ι ℂ) :
    uniformTwoCopyMoment (fun a => X (e a)) = uniformTwoCopyMoment X := by
  ext i j
  simp only [uniformTwoCopyMoment_apply, uniformAverage]
  rw [Fintype.card_congr e, Equiv.sum_comp e (fun b => twoCopyMatrix (X b) i j)]

/-- Independent factors contract their fourth entry tensors over the four
intermediate indices. The order agrees with the order of the original product. -/
theorem uniformTwoCopyMoment_mul {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (X : α → Matrix ι ι ℂ) (Y : β → Matrix ι ι ℂ) :
    uniformTwoCopyMoment (fun p : α × β => X p.1 * Y p.2) =
      uniformTwoCopyMoment X * uniformTwoCopyMoment Y := by
  ext i j
  simp only [uniformTwoCopyMoment_apply, twoCopyMatrix_mul, Matrix.mul_apply,
    uniformAverage_sum_pair]
  exact Finset.sum_congr rfl fun k _ => uniformAverage_prod_pair
    (fun a => twoCopyMatrix (X a) i k) (fun b => twoCopyMatrix (Y b) k j)

/-- The exact one-layer matrix, with the diagonal chirp average enforcing equality
of the two unordered pairs of column indices. -/
def fourierPairKernel (n : ℕ) :
    Matrix (((Fin n) × (Fin n)) × ((Fin n) × (Fin n)))
      (((Fin n) × (Fin n)) × ((Fin n) × (Fin n))) ℂ :=
  fun i j =>
    if (j.1.1 = j.2.1 ∧ j.1.2 = j.2.2) ∨ (j.1.1 = j.2.2 ∧ j.1.2 = j.2.1) then
      twoCopyMatrix (Matrix.of (Driven.fourier n)) i j
    else 0

theorem fourierChirpLayer_twoCopyMoment {n m s : ℕ} (hnm : n ^ 2 ≤ m) :
    uniformTwoCopyMoment (fourierChirpLayer n s (m := m)) = fourierPairKernel n := by
  funext i j
  exact fourierChirpLayer_twoCopyEntryCorrelation hnm _ _ _ _ _ _ _ _

/-- The full fourth moment is the ordered contraction of three copies of the
explicit Fourier kernel for every level and every sufficiently large modulus. -/
theorem threeFourierChirpLayers_twoCopyMoment {n m s : ℕ} (hnm : n ^ 2 ≤ m) :
    uniformTwoCopyMoment (threeFourierChirpLayers n s (m := m)) = fourierPairKernel n ^ 3 := by
  let α := Fin 4 → Fin m
  let X := fourierChirpLayer n s (m := m)
  let e : (α × α) × α ≃ (Fin 3 → α) :=
    { toFun := fun p => ![p.2, p.1.2, p.1.1]
      invFun := fun a => ((a 2, a 1), a 0)
      left_inv := fun _ => rfl
      right_inv := fun a => by
        funext k
        fin_cases k <;> rfl }
  rw [← uniformTwoCopyMoment_equiv e]
  change uniformTwoCopyMoment (fun p : (α × α) × α => (X p.1.1 * X p.1.2) * X p.2) = _
  rw [uniformTwoCopyMoment_mul (fun p : α × α => X p.1 * X p.2) X,
    uniformTwoCopyMoment_mul X X, fourierChirpLayer_twoCopyMoment hnm, pow_succ, pow_two]

private def fourierSignTwo (i j : Fin 2) : ℂ :=
  if i = 0 ∧ j = 0 then -1 else 1

private theorem fourier_eq_sign_two (i j : Fin 2) :
    Driven.fourier 2 i j = fourierSignTwo i j / (Real.sqrt 2 : ℂ) := by
  unfold Driven.fourier fourierSignTwo
  congr 1
  fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff]
  · unfold cis
    convert Complex.exp_pi_mul_I using 2
    ring
  · unfold cis
    convert Complex.exp_two_pi_mul_I using 2
    push_cast
    ring
  · unfold cis
    convert Complex.exp_two_pi_mul_I using 2
    push_cast
    ring
  · unfold cis
    convert Complex.exp_nat_mul_two_pi_mul_I 2 using 2
    push_cast
    ring

private theorem fourierPairKernel_two_apply (i j : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    fourierPairKernel 2 i j =
      if (j.1.1 = j.2.1 ∧ j.1.2 = j.2.2) ∨ (j.1.1 = j.2.2 ∧ j.1.2 = j.2.1) then
        fourierSignTwo i.1.1 j.1.1 * fourierSignTwo i.1.2 j.1.2 *
          (fourierSignTwo i.2.1 j.2.1 * fourierSignTwo i.2.2 j.2.2) / 4
      else 0 := by
  unfold fourierPairKernel
  split_ifs <;> try rfl
  have hconj (a b : Fin 2) : conj (fourierSignTwo a b) = fourierSignTwo a b := by
    unfold fourierSignTwo
    split <;> simp
  have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  change Driven.fourier 2 i.1.1 j.1.1 * Driven.fourier 2 i.1.2 j.1.2 *
    conj (Driven.fourier 2 i.2.1 j.2.1 * Driven.fourier 2 i.2.2 j.2.2) = _
  simp only [fourier_eq_sign_two, map_mul, map_div₀, hconj, Complex.conj_ofReal]
  rw [div_mul_div_comm, div_mul_div_comm, ← pow_two, hsqrt, div_mul_div_comm]
  norm_num

set_option maxHeartbeats 1000000 in
/-- In dimension two the repeated-entry fourth moment of the three layers is
`5/16`. The corresponding normalized Haar value is `1/3`. -/
theorem threeFourierChirpLayers_twoCopyMoment_two_zero {m s : ℕ} (hm : 4 ≤ m) :
    uniformTwoCopyMoment (threeFourierChirpLayers 2 s (m := m)) ((0, 0), (0, 0))
      ((0, 0), (0, 0)) = 5 / 16 := by
  rw [threeFourierChirpLayers_twoCopyMoment (by exact hm), pow_succ, pow_two]
  norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, fourierPairKernel_two_apply,
    fourierSignTwo]

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}

/-- At a fixed port of the canonical schedule, the fourth entry moment at a
positive level is the cube of the explicit kernel. The other settings stay fixed. -/
theorem mixer_twoCopyMoment_at_port (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port)
    (z : Draw t) {s : ℕ} (hs : 0 < s) (hs₀ : s ≤ s₀) :
    uniformTwoCopyMoment
      (fun a : Fin 3 → Fin 4 → Fin t.modulus =>
        mixer t u (Function.update z u (a, (z u).2)) s) =
      fourierPairKernel (D d R s) ^ 3 := by
  simpa only [mixer_eq_threeFourierChirpLayers t u _ hs, Function.update_self] using
    threeFourierChirpLayers_twoCopyMoment (s := s) (schedule_dimension_sq_le_modulus t hR hs₀)

/-- At the bottom level the actual mixer is the identity and its fourth moment
is the identity on the four indices. -/
theorem mixer_twoCopyMoment_at_zero (t : Schedule F d R s₀) (u : t.Port) (z : Draw t) :
    uniformTwoCopyMoment
      (fun a : Fin 3 → Fin 4 → Fin t.modulus =>
        mixer t u (Function.update z u (a, (z u).2)) 0) = 1 := by
  obtain ⟨_, _, hmod, _⟩ := t.layers
  have hm : 0 < t.modulus := lt_of_le_of_lt (Nat.zero_le _) hmod
  have : Nonempty (Fin 3 → Fin 4 → Fin t.modulus) := ⟨fun _ _ => ⟨0, hm⟩⟩
  have hcard : (Fintype.card (Fin 3 → Fin 4 → Fin t.modulus) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hidentity : twoCopyMatrix (1 : Matrix (Fin (D d R 0)) (Fin (D d R 0)) ℂ) = 1 := by
    simp only [twoCopyMatrix, Matrix.one_kronecker_one]
    rw [Matrix.map_one _ (map_zero (starRingEnd ℂ)) (map_one (starRingEnd ℂ)),
      Matrix.one_kronecker_one]
  funext i j
  simp only [uniformTwoCopyMoment_apply, mixer, ite_true, hidentity, uniformAverage, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

end QG.Scalar.Records
