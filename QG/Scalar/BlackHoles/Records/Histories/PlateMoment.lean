import QG.Scalar.BlackHoles.Records.Histories.PairGap

/-! The diagonal covariance of the finite three-layer Fourier/chirp mixer. -/

noncomputable section
open scoped Classical ComplexConjugate Matrix Kronecker

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven

private def plateCharacter (n : ℕ) (z : ℤ) : ℂ :=
  cis (2 * Real.pi * (z : ℝ) / n)

private theorem plateCharacter_zero (n : ℕ) : plateCharacter n 0 = 1 := by
  simp [plateCharacter, cis]

private theorem plateCharacter_add (n : ℕ) (z w : ℤ) :
    plateCharacter n (z + w) = plateCharacter n z * plateCharacter n w := by
  unfold plateCharacter cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem plateCharacter_neg (n : ℕ) (z : ℤ) :
    plateCharacter n (-z) = conj (plateCharacter n z) := by
  unfold plateCharacter cis
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

private theorem plateCharacter_dvd {n : ℕ} [NeZero n] {z : ℤ} (hz : (n : ℤ) ∣ z) :
    plateCharacter n z = 1 := by
  obtain ⟨k, rfl⟩ := hz
  unfold plateCharacter cis
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  field_simp

private theorem plateCharacter_eq_of_dvd_sub {n : ℕ} [NeZero n] {z w : ℤ}
    (h : (n : ℤ) ∣ z - w) : plateCharacter n z = plateCharacter n w := by
  calc
    _ = plateCharacter n (w + (z - w)) := by congr 1; ring
    _ = _ := by rw [plateCharacter_add, plateCharacter_dvd h, mul_one]

private theorem sum_plateCharacter {n : ℕ} [NeZero n] (z : ℤ) :
    (∑ r : Fin n, plateCharacter n (z * (r.val : ℤ))) =
      if (n : ℤ) ∣ z then (n : ℂ) else 0 := by
  have hterm (r : Fin n) : plateCharacter n (z * (r.val : ℤ)) =
      plateCharacter n (-z) * plateCharacter n (z * ((r.val : ℤ) + 1)) := by
    rw [← plateCharacter_add, show z * (r.val : ℤ) = -z + z * ((r.val : ℤ) + 1) by ring]
  simp only [hterm, ← Finset.mul_sum]
  have hsum : (∑ r : Fin n, plateCharacter n (z * ((r.val : ℤ) + 1))) =
      if (n : ℤ) ∣ z then (n : ℂ) else 0 := by
    simpa only [plateCharacter, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, mul_assoc]
      using sum_fourier_character (Nat.pos_of_ne_zero (NeZero.ne n)) z
  rw [hsum]
  split_ifs with h
  · rw [plateCharacter_dvd (dvd_neg.mpr h), one_mul]
  · exact mul_zero _

private def plateDifference {n : ℕ} (p : FourierPairIndex n) : ℤ := (p.1.val : ℤ) - p.2.val

private theorem plateDifference_swap {n : ℕ} (p : FourierPairIndex n) :
    plateDifference p.swap = -plateDifference p := by
  unfold plateDifference
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

private theorem dvd_plateDifference_iff {n : ℕ} (p : FourierPairIndex n) :
    (n : ℤ) ∣ plateDifference p ↔ p.1 = p.2 := by
  constructor
  · intro h
    have hlt : |plateDifference p| < (n : ℤ) := by
      unfold plateDifference
      exact abs_lt.mpr ⟨by omega, by omega⟩
    have he := Int.eq_zero_of_abs_lt_dvd h hlt
    unfold plateDifference at he
    exact Fin.ext (by omega)
  · intro h
    simp [plateDifference, h]

private theorem sum_plateCharacter_difference {n : ℕ} [NeZero n] (z : ℤ) :
    (∑ p : FourierPairIndex n, plateCharacter n (z * plateDifference p)) =
      if (n : ℤ) ∣ z then (n : ℂ) ^ 2 else 0 := by
  rw [Fintype.sum_prod_type]
  have hterm (a b : Fin n) : plateCharacter n (z * plateDifference (a, b)) =
      plateCharacter n (z * (a.val : ℤ)) * conj (plateCharacter n (z * (b.val : ℤ))) := by
    rw [← plateCharacter_neg, ← plateCharacter_add]
    congr 1
    unfold plateDifference
    ring
  simp only [hterm, ← Finset.mul_sum, ← map_sum, ← Finset.sum_mul, sum_plateCharacter]
  split_ifs <;> simp [pow_two]

/-- The centered diagonal of a real level observable. -/
def plateCentered {n : ℕ} (g : Fin n → ℝ) (r : Fin n) : ℝ :=
  g r - (∑ a, g a) / n

theorem sum_plateCentered {n : ℕ} [NeZero n] (g : Fin n → ℝ) : ∑ r, plateCentered g r = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [plateCentered, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The Fourier coefficient of a real diagonal, with the level basis numbered
from one and the frequency represented by an integer modulo the dimension. -/
def plateFourierCoeff {n : ℕ} (g : Fin n → ℝ) (z : ℤ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ r : Fin n, (g r : ℂ) * plateCharacter n (((r.val : ℤ) + 1) * z)

/-- The centered quadratic variance parameter in the diagonal covariance. -/
def plateVariance {n : ℕ} (g : Fin n → ℝ) : ℝ := (n : ℝ)⁻¹ ^ 2 * ∑ r, (g r) ^ 2

/-- The finite-dimensional correction at an integer frequency. -/
def plateCovarianceCorrection {n : ℕ} (g : Fin n → ℝ) (z : ℤ) : ℝ :=
  if (n : ℤ) ∣ z then 0 else (‖plateFourierCoeff g z‖ ^ 2 - plateVariance g) / n

private theorem plateFourierCoeff_zero {n : ℕ} (g : Fin n → ℝ) (hg : ∑ r, g r = 0) :
    plateFourierCoeff g 0 = 0 := by
  rw [plateFourierCoeff]
  simp only [mul_zero, plateCharacter_zero, mul_one, ← Complex.ofReal_sum, hg, Complex.ofReal_zero]

private theorem plateFourierCoeff_neg {n : ℕ} (g : Fin n → ℝ) (z : ℤ) :
    plateFourierCoeff g (-z) = conj (plateFourierCoeff g z) := by
  simp only [plateFourierCoeff, map_mul, map_inv₀, Complex.conj_natCast, map_sum,
    Complex.conj_ofReal, mul_neg, plateCharacter_neg]

private theorem plateFourierCoeff_periodic {n : ℕ} [NeZero n] (g : Fin n → ℝ) {z w : ℤ}
    (h : (n : ℤ) ∣ z - w) : plateFourierCoeff g z = plateFourierCoeff g w := by
  unfold plateFourierCoeff
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  apply plateCharacter_eq_of_dvd_sub
  rw [← mul_sub]
  exact Dvd.dvd.mul_left h _

private theorem fourier_chi {n : ℕ} (i j : Fin n) :
    Driven.fourier n i j = ((Real.sqrt n : ℝ) : ℂ)⁻¹ *
      plateCharacter n (((i.val : ℤ) + 1) * ((j.val : ℤ) + 1)) := by
  rw [Driven.fourier, plateCharacter, div_eq_mul_inv, mul_comm]
  congr 2
  push_cast
  ring

private theorem fourier_row_conj_mul {n : ℕ} (r i j : Fin n) :
    conj (Driven.fourier n r i) * Driven.fourier n r j =
      (n : ℂ)⁻¹ * plateCharacter n (((r.val : ℤ) + 1) * ((j.val : ℤ) - i.val)) := by
  rw [fourier_chi, fourier_chi]
  simp only [map_mul, map_inv₀, Complex.conj_ofReal, ← plateCharacter_neg]
  rw [mul_mul_mul_comm, ← plateCharacter_add, ← pow_two, inv_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  congr 2
  ring

private def differenceMatrix (n : ℕ) : Matrix (FourierPairIndex n) (FourierPairIndex n) ℂ :=
  Matrix.of fun p q => (n : ℂ)⁻¹ ^ 2 * plateCharacter n (plateDifference p * plateDifference q)

private theorem tensor_cross_entry {n : ℕ} (p q : FourierPairIndex n) :
    fourierTensor n (p, p) (q, q.swap) = differenceMatrix n p q ∧
      fourierTensor n (p, p.swap) (q, q) = differenceMatrix n p q := by
  have heq : fourierTensor n (p, p) (q, q.swap) = differenceMatrix n p q := by
    change Driven.fourier n p.1 q.1 * Driven.fourier n p.2 q.2 *
      conj (Driven.fourier n p.1 q.2 * Driven.fourier n p.2 q.1) = _
    rw [map_mul]
    calc
      _ = (conj (Driven.fourier n p.1 q.2) * Driven.fourier n p.1 q.1) *
          (conj (Driven.fourier n p.2 q.1) * Driven.fourier n p.2 q.2) := by ring
      _ = _ := by
        rw [fourier_row_conj_mul, fourier_row_conj_mul, mul_mul_mul_comm, ← pow_two,
          ← plateCharacter_add]
        change _ = (n : ℂ)⁻¹ ^ 2 * plateCharacter n (plateDifference p * plateDifference q)
        congr 2
        unfold plateDifference
        ring
  refine ⟨heq, ?_⟩
  rw [← heq]
  change Driven.fourier n p.1 q.1 * Driven.fourier n p.2 q.2 *
    conj (Driven.fourier n p.2 q.1 * Driven.fourier n p.1 q.2) = _
  rw [mul_comm (Driven.fourier n p.2 q.1)]
  rfl

private theorem differenceMatrix_comm {n : ℕ} (p q : FourierPairIndex n) :
    differenceMatrix n p q = differenceMatrix n q p := by
  simp only [differenceMatrix, Matrix.of_apply, mul_comm (plateDifference p)]

private theorem sum_differenceMatrix {n : ℕ} [NeZero n] (p : FourierPairIndex n) :
    (∑ q, differenceMatrix n p q) = if p.1 = p.2 then 1 else 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [differenceMatrix, Matrix.of_apply, ← Finset.mul_sum,
    sum_plateCharacter_difference, dvd_plateDifference_iff]
  split_ifs <;> simp [inv_pow, hn]

private theorem differenceMatrix_sq_apply {n : ℕ} [NeZero n] (p q : FourierPairIndex n) :
    (differenceMatrix n ^ 2) p q =
      if (n : ℤ) ∣ plateDifference p + plateDifference q then (n : ℂ)⁻¹ ^ 2 else 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [pow_two, Matrix.mul_apply]
  have hterm (r : FourierPairIndex n) :
      differenceMatrix n p r * differenceMatrix n r q =
        (n : ℂ)⁻¹ ^ 4 * plateCharacter n ((plateDifference p + plateDifference q) * plateDifference r) := by
    simp only [differenceMatrix, Matrix.of_apply]
    rw [mul_mul_mul_comm, ← pow_add, ← plateCharacter_add]
    congr 2
    ring
  simp only [hterm, ← Finset.mul_sum, sum_plateCharacter_difference]
  split_ifs
  · field_simp
  · exact mul_zero _

private theorem sum_pair_diagonal {A : Type*} [AddCommMonoid A] {n : ℕ}
    (f : FourierPairIndex n → A) :
    (∑ p, if p.1 = p.2 then f p else 0) = ∑ a : Fin n, f (a, a) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a, ite_eq_left rfl]
  · exact fun b _ hb => ite_eq_right (Ne.symm hb)
  · simp

private theorem sum_pair_distinct {A : Type*} [AddCommGroup A] {n : ℕ}
    (f : FourierPairIndex n → A) :
    (∑ p, if p.1 = p.2 then 0 else f p) = (∑ p, f p) - ∑ a : Fin n, f (a, a) := by
  rw [← sum_pair_diagonal f, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp

private theorem sum_distinct_differenceMatrix {n : ℕ} [NeZero n] (q : FourierPairIndex n) :
    (∑ p, if p.1 = p.2 then 0 else differenceMatrix n p q) =
      (if q.1 = q.2 then 1 else 0) - (n : ℂ)⁻¹ := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [sum_pair_distinct, show (∑ p, differenceMatrix n p q) = ∑ p, differenceMatrix n q p from
    Finset.sum_congr rfl fun p _ => differenceMatrix_comm p q, sum_differenceMatrix]
  congr 1
  simp only [differenceMatrix, Matrix.of_apply, plateDifference, sub_self, zero_mul,
    plateCharacter_zero, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private theorem plateDifference_add_dvd_iff {n : ℕ} [NeZero n] (p q : FourierPairIndex n) :
    (n : ℤ) ∣ plateDifference p + plateDifference q ↔ p.1 - p.2 = q.2 - q.1 := by
  have hd (a b : Fin n) : (n : ℤ) ∣ ((a - b).val : ℤ) - ((a.val : ℤ) - b.val) := by
    rw [Fin.intCast_val_sub_eq_sub_add_ite]
    split_ifs
    · simp
    · exact ⟨1, by ring⟩
  have h := dvd_neg.mpr (hd q.2 q.1)
  have hcombined : (n : ℤ) ∣ plateDifference ((p.1 - p.2), (q.2 - q.1)) -
      (plateDifference p + plateDifference q) := by
    convert dvd_add (hd p.1 p.2) h using 1
    unfold plateDifference
    ring
  let r : FourierPairIndex n := (p.1 - p.2, q.2 - q.1)
  refine ⟨fun hp => (dvd_plateDifference_iff r).mp ?_, fun hp => ?_⟩
  · simpa only [sub_add_cancel] using dvd_add hcombined hp
  · simpa only [r, sub_sub_cancel] using dvd_sub ((dvd_plateDifference_iff r).mpr hp) hcombined

private def plateWeight {n : ℕ} (g : Fin n → ℝ) (p : FourierPairIndex n) : ℂ :=
  (‖plateFourierCoeff g (plateDifference p)‖ ^ 2 : ℝ)

private theorem plateWeight_diagonal {n : ℕ} (g : Fin n → ℝ) (hg : ∑ a, g a = 0)
    (p : FourierPairIndex n) (hp : p.1 = p.2) : plateWeight g p = 0 := by
  simp [plateWeight, plateDifference, hp, plateFourierCoeff_zero g hg]

private theorem plateWeight_first {n : ℕ} (g : Fin n → ℝ) (q : FourierPairIndex n) :
    (∑ p : FourierPairIndex n, (g p.1 : ℂ) * (g p.2 : ℂ) * differenceMatrix n p q) =
      plateWeight g q := by
  let z := plateDifference q
  have hterm (a b : Fin n) :
      (g a : ℂ) * (g b : ℂ) * differenceMatrix n (a, b) q =
        ((n : ℂ)⁻¹ * ((g a : ℂ) * plateCharacter n (((a.val : ℤ) + 1) * z))) *
          conj ((n : ℂ)⁻¹ * ((g b : ℂ) * plateCharacter n (((b.val : ℤ) + 1) * z))) := by
    have hphase : plateDifference (a, b) * z =
        ((a.val : ℤ) + 1) * z + -(((b.val : ℤ) + 1) * z) := by
      unfold plateDifference
      ring
    change (g a : ℂ) * (g b : ℂ) * ((n : ℂ)⁻¹ ^ 2 * plateCharacter n (plateDifference (a, b) * z)) = _
    rw [hphase, plateCharacter_add, plateCharacter_neg]
    simp only [map_mul, map_inv₀, Complex.conj_natCast, Complex.conj_ofReal]
    ring
  rw [Fintype.sum_prod_type]
  simp only [hterm, ← Finset.mul_sum, ← map_sum, ← Finset.sum_mul]
  simpa only [plateWeight, plateFourierCoeff, z, Complex.ofReal_pow] using
    Complex.mul_conj' (plateFourierCoeff g z)

private theorem sum_plateWeight {n : ℕ} [NeZero n] (g : Fin n → ℝ) :
    (∑ p, plateWeight g p) = ∑ a, (g a : ℂ) ^ 2 := by
  simp only [← plateWeight_first g]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_differenceMatrix, mul_ite, mul_one, mul_zero]
  rw [sum_pair_diagonal]
  simp only [pow_two]

private theorem plateWeight_mul_difference_sq {n : ℕ} [NeZero n] (g : Fin n → ℝ)
    (q : FourierPairIndex n) :
    (∑ p, plateWeight g p * (differenceMatrix n ^ 2) p q) = plateWeight g q / n := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hf (p : FourierPairIndex n) (hp : (n : ℤ) ∣ plateDifference p + plateDifference q) :
      plateWeight g p = plateWeight g q := by
    unfold plateWeight
    rw [plateFourierCoeff_periodic g (w := -plateDifference q) (by simpa using hp),
      plateFourierCoeff_neg, Complex.norm_conj]
  have hterm (p : FourierPairIndex n) :
      plateWeight g p * (differenceMatrix n ^ 2) p q =
        if p.1 - p.2 = q.2 - q.1 then plateWeight g q * (n : ℂ)⁻¹ ^ 2 else 0 := by
    rw [differenceMatrix_sq_apply]
    by_cases hp : (n : ℤ) ∣ plateDifference p + plateDifference q
    · rw [ite_eq_left hp, hf p hp, ite_eq_left ((plateDifference_add_dvd_iff p q).mp hp)]
    · rw [ite_eq_right hp, ite_eq_right (mt (plateDifference_add_dvd_iff p q).mpr hp), mul_zero]
  simp only [hterm]
  rw [Fintype.sum_prod_type_right]
  have hsum (b : Fin n) :
      (∑ a : Fin n, if a - b = q.2 - q.1 then plateWeight g q * (n : ℂ)⁻¹ ^ 2 else 0) =
        plateWeight g q * (n : ℂ)⁻¹ ^ 2 := by
    simp only [sub_eq_iff_eq_add]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private def plateRow {n : ℕ} (x y : FourierPairIndex n → ℂ) (j : FourierMomentIndex n) : ℂ :=
  if j.2 = j.1 then x j.1 else if j.2 = j.1.swap then y j.1 else 0

-- The two retained orientations share the coincident pairs. The first branch
-- of plateRow assigns those coordinates only to the straight sum.
private theorem sum_plateRow_mul {n : ℕ} (x y : FourierPairIndex n → ℂ)
    (f : FourierMomentIndex n → ℂ) :
    (∑ j, plateRow x y j * f j) =
      (∑ p, x p * f (p, p)) + ∑ p, if p.1 = p.2 then 0 else y p * f (p, p.swap) := by
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs : p.swap = p ↔ p.1 = p.2 := by
    simp [Prod.ext_iff, eq_comm (a := p.2) (b := p.1)]
  have h (q : FourierPairIndex n) :
      plateRow x y (p, q) * f (p, q) =
        (if q = p then x p * f (p, p) else 0) +
          (if p.1 = p.2 then 0 else if q = p.swap then y p * f (p, p.swap) else 0) := by
    by_cases hp : p.1 = p.2
    · by_cases hq : q = p <;> simp [plateRow, hp, hs.mpr hp, hq]
    · by_cases hq : q = p
      · simp [plateRow, hp, hq, Ne.symm (hs.not.mpr hp)]
      · by_cases he : q = p.swap <;> simp [plateRow, hp, hq, he, hs.not.mpr hp]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> simp

private theorem plateKernel_apply {n : ℕ} (i j : FourierMomentIndex n) :
    fourierPairKernel n i j =
      if j.2 = j.1 ∨ j.2 = j.1.swap then fourierTensor n i j else 0 := by
  rw [fourierPairKernel_eq_tensor_mul_projection, unorderedPairProjection, Matrix.mul_diagonal]
  have h : j.1 = j.2.swap ↔ j.2 = j.1.swap := by
    constructor <;> intro he <;> simpa using congrArg Prod.swap he.symm
  simp only [eq_comm (a := j.1) (b := j.2), h, mul_ite, mul_one, mul_zero]

private theorem plateRow_step {n : ℕ} (x y : FourierPairIndex n → ℂ) :
    plateRow x y ᵥ* fourierPairKernel n =
      plateRow
        (fun q => (∑ p, x p) * (n : ℂ)⁻¹ ^ 2 +
          ∑ p, if p.1 = p.2 then 0 else y p * differenceMatrix n p q)
        (fun q => (x ᵥ* differenceMatrix n) q +
          (∑ p, if p.1 = p.2 then 0 else y p) * (n : ℂ)⁻¹ ^ 2) := by
  funext j
  rw [Matrix.vecMul, dotProduct, sum_plateRow_mul]
  by_cases hs : j.2 = j.1
  · have hj : j = (j.1, j.1) := Prod.ext rfl hs
    rw [hj]
    simp only [plateRow, ite_true, plateKernel_apply, eq_self, true_or,
      (fourierTensor_same_orientation _ _).1, (tensor_cross_entry _ _).2, Finset.sum_mul]
  · by_cases ht : j.2 = j.1.swap
    · have hj : j = (j.1, j.1.swap) := Prod.ext rfl ht
      have hne : j.1.swap ≠ j.1 := by simpa [ht] using hs
      rw [hj]
      simp only [plateRow, hne, ite_false, ite_true, plateKernel_apply, eq_self, or_true,
        (fourierTensor_same_orientation _ _).2, (tensor_cross_entry _ _).1, Matrix.vecMul, dotProduct,
        Finset.sum_mul, ite_mul, zero_mul]
    · simp [plateKernel_apply, plateRow, hs, ht]

private def plateInitialRow {n : ℕ} (g : Fin n → ℝ) : FourierMomentIndex n → ℂ :=
  plateRow (fun p => (g p.1 : ℂ) * (g p.2 : ℂ)) 0

private theorem plateInitialRow_step {n : ℕ} (g : Fin n → ℝ) (hg : ∑ a, g a = 0) :
    plateInitialRow g ᵥ* fourierPairKernel n = plateRow 0 (plateWeight g) := by
  have hzero : (∑ a, (g a : ℂ)) = 0 := by rw [← Complex.ofReal_sum, hg, Complex.ofReal_zero]
  have hsum : (∑ p : FourierPairIndex n, (g p.1 : ℂ) * (g p.2 : ℂ)) = 0 := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, hzero, mul_zero, Finset.sum_const_zero]
  rw [plateInitialRow, plateRow_step]
  simp only [hsum, zero_mul, Pi.zero_apply, ite_self, Finset.sum_const_zero, add_zero,
    Matrix.vecMul, dotProduct, plateWeight_first]
  rfl

private theorem plateVariance_cast {n : ℕ} (g : Fin n → ℝ) :
    (plateVariance g : ℂ) = (n : ℂ)⁻¹ ^ 2 * ∑ a, (g a : ℂ) ^ 2 := by
  simp only [plateVariance, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum]

private theorem plateWeight_step {n : ℕ} [NeZero n] (g : Fin n → ℝ) (hg : ∑ a, g a = 0) :
    plateRow 0 (plateWeight g) ᵥ* fourierPairKernel n =
      plateRow (plateWeight g ᵥ* differenceMatrix n) (fun _ => (plateVariance g : ℂ)) := by
  have hzero (p : FourierPairIndex n) :
      (if p.1 = p.2 then 0 else plateWeight g p) = plateWeight g p := by
    split_ifs with h
    · exact (plateWeight_diagonal g hg p h).symm
    · rfl
  have hterm (p q : FourierPairIndex n) :
      (if p.1 = p.2 then 0 else plateWeight g p * differenceMatrix n p q) =
        plateWeight g p * differenceMatrix n p q := by
    rw [← hzero p]
    split_ifs <;> simp
  simp only [plateRow_step, Pi.zero_apply, Finset.sum_const_zero, zero_mul, zero_add,
    hterm, hzero, Matrix.zero_vecMul, sum_plateWeight, plateVariance_cast,
    mul_comm ((n : ℂ)⁻¹ ^ 2)]
  rfl

private theorem sum_plateWeight_vecMul {n : ℕ} [NeZero n] (g : Fin n → ℝ) (hg : ∑ a, g a = 0) :
    (∑ q, (plateWeight g ᵥ* differenceMatrix n) q) = 0 := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_differenceMatrix, mul_ite, mul_one, mul_zero, sum_pair_diagonal]
  exact Finset.sum_eq_zero fun a _ => plateWeight_diagonal g hg (a, a) rfl

private theorem plateConstant_step {n : ℕ} [NeZero n] (g : Fin n → ℝ) (hg : ∑ a, g a = 0) :
    plateRow (plateWeight g ᵥ* differenceMatrix n) (fun _ => (plateVariance g : ℂ)) ᵥ*
        fourierPairKernel n =
      plateRow
        (fun q => (plateVariance g : ℂ) * ((if q.1 = q.2 then 1 else 0) - (n : ℂ)⁻¹))
        (fun q => (plateVariance g : ℂ) + (plateWeight g q - (plateVariance g : ℂ)) / n) := by
  let ν : ℂ := plateVariance g
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hstraight (q : FourierPairIndex n) :
      (∑ p, if p.1 = p.2 then 0 else ν * differenceMatrix n p q) =
        ν * ((if q.1 = q.2 then 1 else 0) - (n : ℂ)⁻¹) := by
    rw [← sum_distinct_differenceMatrix q, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  have hswap (q : FourierPairIndex n) :
      ((plateWeight g ᵥ* differenceMatrix n) ᵥ* differenceMatrix n) q = plateWeight g q / n := by
    rw [Matrix.vecMul_vecMul, ← pow_two]
    exact plateWeight_mul_difference_sq g q
  have hconst : (∑ p : FourierPairIndex n, if p.1 = p.2 then 0 else ν) * (n : ℂ)⁻¹ ^ 2 =
      ν - ν / n := by
    rw [sum_pair_distinct]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul]
    field_simp
  have hlast (q : FourierPairIndex n) :
      plateWeight g q / n + (ν - ν / n) = ν + (plateWeight g q - ν) / n := by ring
  change plateRow _ (fun _ => ν) ᵥ* _ =
    plateRow _ (fun q => ν + (plateWeight g q - ν) / n)
  simp only [plateRow_step, sum_plateWeight_vecMul g hg, zero_mul, zero_add, hstraight,
    hswap, hconst, hlast]
  rfl

private theorem plateInitialRow_cube {n : ℕ} [NeZero n] (g : Fin n → ℝ) (hg : ∑ a, g a = 0) :
    plateInitialRow g ᵥ* fourierPairKernel n ^ 3 =
      plateRow
        (fun q => (plateVariance g : ℂ) * ((if q.1 = q.2 then 1 else 0) - (n : ℂ)⁻¹))
        (fun q => (plateVariance g : ℂ) + (plateWeight g q - (plateVariance g : ℂ)) / n) := by
  rw [pow_succ, pow_two, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
    plateInitialRow_step g hg, plateWeight_step g hg, plateConstant_step g hg]

/-- Conjugation of the real diagonal by the mixer in the ordered level basis. -/
def plateObservable {n : ℕ} (g : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Uᴴ * Matrix.diagonal (fun r => (g r : ℂ)) * U

private theorem plateObservable_apply {n : ℕ} (g : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : plateObservable g U i j = ∑ r, (g r : ℂ) * (U r j * conj (U r i)) := by
  rw [plateObservable, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  change conj (U r i) * (g r : ℂ) * U r j = _
  ring

private theorem plateAverage_sum {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℂ) :
    uniformAverage (fun a => ∑ b, f a b) = ∑ b, uniformAverage (fun a => f a b) := by
  simp only [uniformAverage, ← Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem plateAverage_mul_const {α : Type*} [Fintype α] (c : ℂ) (f : α → ℂ) :
    uniformAverage (fun a => c * f a) = c * uniformAverage f := by
  rw [uniformAverage, uniformAverage, ← Finset.mul_sum, mul_left_comm]

private theorem plateObservable_product_average {α : Type*} [Fintype α] {n : ℕ}
    (U : α → Matrix (Fin n) (Fin n) ℂ) (g : Fin n → ℝ) (i j k l : Fin n) :
    uniformAverage (fun a => plateObservable g (U a) i j * plateObservable g (U a) k l) =
      (plateInitialRow g ᵥ* uniformTwoCopyMoment U) ((j, l), (i, k)) := by
  have hterm (a : α) :
      plateObservable g (U a) i j * plateObservable g (U a) k l =
        ∑ p : FourierPairIndex n, ((g p.1 : ℂ) * (g p.2 : ℂ)) *
          (U a p.1 j * U a p.2 l * conj (U a p.1 i * U a p.2 k)) := by
    rw [plateObservable_apply, plateObservable_apply, Fintype.sum_prod_type, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul]
    ring
  simp only [hterm, plateAverage_sum, plateAverage_mul_const]
  rw [plateInitialRow, Matrix.vecMul, dotProduct, sum_plateRow_mul]
  simp only [Pi.zero_apply, zero_mul, ite_self, Finset.sum_const_zero, add_zero]
  rfl

/-- Entry covariance under a finite family with the three-layer two-copy moment.
The input diagonal is real and has mean zero. -/
theorem plateObservable_covariance_of_twoCopyMoment {α : Type*} [Fintype α]
    {n : ℕ} [NeZero n] (U : α → Matrix (Fin n) (Fin n) ℂ)
    (hU : uniformTwoCopyMoment U = fourierPairKernel n ^ 3)
    (g : Fin n → ℝ) (hg : ∑ a, g a = 0) (i j k l : Fin n) :
    uniformAverage (fun a => plateObservable g (U a) i j * plateObservable g (U a) k l) =
      (if i = j ∧ k = l then -(plateVariance g : ℂ) / n else 0) +
        (if i = l ∧ j = k then (plateVariance g : ℂ) +
          (plateCovarianceCorrection g ((j.val : ℤ) - i.val) : ℂ) else 0) := by
  rw [plateObservable_product_average, hU, plateInitialRow_cube g hg]
  have hdvd : (n : ℤ) ∣ ((j.val : ℤ) - i.val) ↔ j = i := dvd_plateDifference_iff (j, i)
  by_cases hs : i = j ∧ k = l
  · obtain ⟨hi, hk⟩ := hs
    subst i
    subst k
    by_cases hj : j = l
    · subst l
      simp [plateRow, plateCovarianceCorrection, div_eq_mul_inv]
      ring
    · simp [plateRow, hj, div_eq_mul_inv]
  · by_cases ht : i = l ∧ j = k
    · obtain ⟨rfl, rfl⟩ := ht
      have hj : j ≠ i := fun he => hs ⟨he.symm, he⟩
      simp [plateRow, Prod.ext_iff, Ne.symm hj, hj, plateCovarianceCorrection, hdvd,
        plateWeight, plateDifference]
    · have hs' : ((i, k) : FourierPairIndex n) ≠ (j, l) := mt (Prod.mk.inj) hs
      have ht' : ((i, k) : FourierPairIndex n) ≠ (j, l).swap :=
        fun he => ht ⟨congrArg Prod.fst he, (congrArg Prod.snd he).symm⟩
      simp only [plateRow, hs, ht, hs', ht', ite_false, add_zero]

/-- The entry covariance for independent uniform chirps in the three-layer mixer. -/
theorem threeFourierChirpLayers_plate_covariance {n m s : ℕ} [NeZero n] (hnm : n ^ 2 ≤ m)
    (g : Fin n → ℝ) (i j k l : Fin n) :
    uniformAverage (fun a =>
      plateObservable (plateCentered g) (threeFourierChirpLayers n s (m := m) a) i j *
      plateObservable (plateCentered g) (threeFourierChirpLayers n s (m := m) a) k l) =
      (if i = j ∧ k = l then -(plateVariance (plateCentered g) : ℂ) / n else 0) +
        (if i = l ∧ j = k then (plateVariance (plateCentered g) : ℂ) +
          (plateCovarianceCorrection (plateCentered g) ((j.val : ℤ) - i.val) : ℂ) else 0) :=
  plateObservable_covariance_of_twoCopyMoment _ (threeFourierChirpLayers_twoCopyMoment hnm)
    _ (sum_plateCentered g) i j k l

private theorem plateDimension_neZero (d : Mesh) (R : ℝ) (s : ℕ) : NeZero (D d R s) := by
  have h : 1 ≤ D d R s := by
    unfold D dim
    apply (Nat.le_floor_iff (Real.exp_nonneg _)).mpr
    simp only [Nat.cast_one, Real.one_le_exp_iff]
    exact mul_nonneg d.positive.2.2.2.2.2.1.le (sq_nonneg _)
  exact ⟨by omega⟩

/-- The entry covariance for the canonical mixer at a fixed positive level and
port, averaging over the chirp settings at that port. -/
theorem mixer_plate_covariance_at_port {F : Barrier} {d : Mesh} {R : ℝ} {s₀ s : ℕ}
    (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) (z : Draw t)
    (hs : 0 < s) (hs₀ : s ≤ s₀)
    (g : Fin (D d R s) → ℝ) (i j k l : Fin (D d R s)) :
    uniformAverage (fun a =>
      plateObservable (plateCentered g) (mixer t u (Function.update z u (a, (z u).2)) s) i j *
      plateObservable (plateCentered g) (mixer t u (Function.update z u (a, (z u).2)) s) k l) =
      (if i = j ∧ k = l then -(plateVariance (plateCentered g) : ℂ) / (D d R s : ℂ) else 0) +
        (if i = l ∧ j = k then (plateVariance (plateCentered g) : ℂ) +
          (plateCovarianceCorrection (plateCentered g) ((j.val : ℤ) - i.val) : ℂ) else 0) := by
  let _ := plateDimension_neZero d R s
  exact plateObservable_covariance_of_twoCopyMoment _ (mixer_twoCopyMoment_at_port t hR u z hs hs₀)
    _ (sum_plateCentered g) i j k l

private theorem plateVariance_nonneg {n : ℕ} (g : Fin n → ℝ) : 0 ≤ plateVariance g := by
  unfold plateVariance
  positivity

private theorem sum_differenceMatrix_column {n : ℕ} [NeZero n] (p : FourierPairIndex n) (b : Fin n) :
    (∑ a : Fin n, differenceMatrix n p (a, b)) =
      if p.1 = p.2 then (n : ℂ)⁻¹ else 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hterm (a : Fin n) : plateDifference p * plateDifference (a, b) =
      plateDifference p * (-(b.val : ℤ)) + plateDifference p * (a.val : ℤ) := by
    change plateDifference p * ((a.val : ℤ) - b.val) = _
    ring
  simp only [differenceMatrix, Matrix.of_apply, hterm, plateCharacter_add,
    ← Finset.mul_sum, sum_plateCharacter, dvd_plateDifference_iff]
  split_ifs with h
  · rw [show plateDifference p = 0 by simp [plateDifference, h], zero_mul, plateCharacter_zero, one_mul]
    field_simp
  · simp

private theorem sum_plateWeight_column {n : ℕ} [NeZero n] (g : Fin n → ℝ) (b : Fin n) :
    (∑ a : Fin n, ‖plateFourierCoeff g ((a.val : ℤ) - b.val)‖ ^ 2) =
      (n : ℝ) * plateVariance g := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have he : (∑ a : Fin n, plateWeight g (a, b)) = (n : ℂ) * (plateVariance g : ℂ) := by
    simp only [← plateWeight_first g]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_differenceMatrix_column, mul_ite, mul_zero, sum_pair_diagonal,
      plateVariance_cast]
    rw [← Finset.sum_mul]
    simp only [← pow_two]
    field_simp
  simpa only [plateWeight, plateDifference, Complex.re_sum, Complex.ofReal_re,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul] using congrArg Complex.re he

/-- The absolute column sum of the finite-dimensional covariance correction. -/
theorem plateCovarianceCorrection_column_bound {n : ℕ} [NeZero n] (g : Fin n → ℝ) (b : Fin n) :
    (∑ a : Fin n, |plateCovarianceCorrection g ((a.val : ℤ) - b.val)|) ≤ 2 * plateVariance g := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hν := plateVariance_nonneg g
  calc
    _ ≤ ∑ a : Fin n, (‖plateFourierCoeff g ((a.val : ℤ) - b.val)‖ ^ 2 + plateVariance g) / n := by
      refine Finset.sum_le_sum fun a _ => ?_
      unfold plateCovarianceCorrection
      split_ifs
      · simp only [abs_zero]
        positivity
      · rw [abs_div, abs_of_pos hn]
        apply div_le_div_of_nonneg_right _ hn.le
        have hc := sq_nonneg ‖plateFourierCoeff g ((a.val : ℤ) - b.val)‖
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, sum_plateWeight_column]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring

/-- The absolute row sum of the finite-dimensional covariance correction. -/
theorem plateCovarianceCorrection_row_bound {n : ℕ} [NeZero n] (g : Fin n → ℝ) (a : Fin n) :
    (∑ b : Fin n, |plateCovarianceCorrection g ((a.val : ℤ) - b.val)|) ≤ 2 * plateVariance g := by
  have h (z : ℤ) : plateCovarianceCorrection g (-z) = plateCovarianceCorrection g z := by
    simp only [plateCovarianceCorrection, dvd_neg, plateFourierCoeff_neg, Complex.norm_conj]
  calc
    _ = ∑ b : Fin n, |plateCovarianceCorrection g ((b.val : ℤ) - a.val)| := by
      exact Finset.sum_congr rfl fun b _ =>
        congrArg abs ((congrArg (plateCovarianceCorrection g) (neg_sub _ _)).symm.trans (h _))
    _ ≤ _ := plateCovarianceCorrection_column_bound g a

/-- The absolute sum of the correction over one period. -/
theorem plateCovarianceCorrection_frequency_bound {n : ℕ} [NeZero n] (g : Fin n → ℝ) :
    (∑ z : Fin n, |plateCovarianceCorrection g (z.val : ℤ)|) ≤ 2 * plateVariance g := by
  simpa using plateCovarianceCorrection_column_bound g 0

/-- The normalized trace of a real diagonal. -/
def plateMean {n : ℕ} (g : Fin n → ℝ) : ℝ := (∑ r, g r) / n

private theorem plateAverage_add {α : Type*} [Fintype α] (f h : α → ℂ) :
    uniformAverage (fun a => f a + h a) = uniformAverage f + uniformAverage h := by
  simp only [uniformAverage, Finset.sum_add_distrib, mul_add]

private theorem plateAverage_const {α : Type*} [Fintype α] [Nonempty α] (c : ℂ) :
    uniformAverage (fun _ : α => c) = c := by
  have h : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [uniformAverage, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ h, one_mul]

private theorem plateObservable_center_split {n : ℕ} (g : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    plateObservable g U = plateObservable (plateCentered g) U + (plateMean g : ℂ) • 1 := by
  have hunit : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hd : Matrix.diagonal (fun r => (g r : ℂ)) =
      Matrix.diagonal (fun r => (plateCentered g r : ℂ)) + (plateMean g : ℂ) • 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [plateCentered, plateMean]
    · simp [h]
  rw [plateObservable, hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, hunit]
  rfl

private theorem plateObservable_center_average {α : Type*} [Fintype α] {n : ℕ}
    (U : α → Matrix (Fin n) (Fin n) ℂ)
    (hfirst : ∀ r i j, uniformEntryCorrelation U r r i j = if i = j then (n : ℂ)⁻¹ else 0)
    (g : Fin n → ℝ) (hg : ∑ a, g a = 0) (i j : Fin n) :
    uniformAverage (fun a => plateObservable g (U a) i j) = 0 := by
  have hsum : (∑ r, (g r : ℂ)) = 0 := by rw [← Complex.ofReal_sum, hg, Complex.ofReal_zero]
  simp only [plateObservable_apply, plateAverage_sum, plateAverage_mul_const]
  change (∑ r, (g r : ℂ) * uniformEntryCorrelation U r r j i) = 0
  simp only [hfirst, ← Finset.sum_mul, hsum, zero_mul]

private theorem plateObservable_product {α : Type*} [Fintype α] [Nonempty α]
    {n : ℕ} [NeZero n] (U : α → Matrix (Fin n) (Fin n) ℂ)
    (hunit : ∀ a, U a ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hfirst : ∀ r i j, uniformEntryCorrelation U r r i j = if i = j then (n : ℂ)⁻¹ else 0)
    (hsecond : uniformTwoCopyMoment U = fourierPairKernel n ^ 3)
    (g : Fin n → ℝ) (i j k l : Fin n) :
    uniformAverage (fun a => plateObservable g (U a) i j * plateObservable g (U a) k l) =
      (if i = j ∧ k = l then (plateMean g : ℂ) ^ 2 - (plateVariance (plateCentered g) : ℂ) / n
        else 0) +
      (if i = l ∧ j = k then (plateVariance (plateCentered g) : ℂ) +
        (plateCovarianceCorrection (plateCentered g) ((j.val : ℤ) - i.val) : ℂ) else 0) := by
  let p : ℂ := plateMean g
  let c (a : α) := plateObservable (plateCentered g) (U a)
  let d (x y : Fin n) : ℂ := if x = y then p else 0
  have hentry (a : α) (x y : Fin n) : plateObservable g (U a) x y = c a x y + d x y := by
    rw [plateObservable_center_split g (U a) (hunit a), Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    simp only [d, c, p, mul_ite, mul_one, mul_zero]
  have hterm (a : α) :
      plateObservable g (U a) i j * plateObservable g (U a) k l =
        c a i j * c a k l + d k l * c a i j + d i j * c a k l + d i j * d k l := by
    rw [hentry, hentry]
    ring
  have hc (x y : Fin n) : uniformAverage (fun a => c a x y) = 0 :=
    plateObservable_center_average U hfirst _ (sum_plateCentered g) x y
  simp only [hterm, plateAverage_add, plateAverage_mul_const, hc, mul_zero, add_zero,
    plateAverage_const]
  change uniformAverage (fun a =>
      plateObservable (plateCentered g) (U a) i j * plateObservable (plateCentered g) (U a) k l) +
    d i j * d k l = _
  rw [plateObservable_covariance_of_twoCopyMoment U hsecond _ (sum_plateCentered g)]
  by_cases hi : i = j <;> by_cases hk : k = l <;> simp [d, p, hi, hk]
  ring

open scoped Matrix.Norms.Frobenius

private theorem plateFrobenius_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Matrix ι κ ℂ) :
    ‖X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

theorem plateTrace_frobenius_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Matrix ι κ ℂ) :
    Matrix.trace (X * Xᴴ) = (‖X‖ ^ 2 : ℝ) := by
  rw [plateFrobenius_sq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (Complex.mul_conj' (X i j)).trans (Complex.ofReal_pow _ _).symm

private theorem plateTrace_child {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℂ) (X Y : Matrix ι ι ℂ) :
    Matrix.trace ((A * X * Aᴴ) * (A * Y * Aᴴ)ᴴ) =
      Matrix.trace (X * (Aᴴ * A) * Yᴴ * (Aᴴ * A)) := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm A]
  simp only [Matrix.mul_assoc]

private theorem plateTrace_four {n : ℕ} (X Y M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (X * M * Yᴴ * M) =
      ∑ i, ∑ j, ∑ k, ∑ l, (X i j * conj (Y l k)) * (M j k * M l i) := by
  simp only [Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      change X i j * (M j k * (conj (Y l k) * M l i)) = _
      ring

private theorem plateSum_straight {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, if j = k ∧ l = i then f i j k l else 0) =
      ∑ i, ∑ j, f i j j i := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · simp only [eq_self, true_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · exact fun k _ hk => Finset.sum_eq_zero fun l _ => ite_eq_right (fun he => hk he.1.symm)
  · simp

private theorem plateSum_swapped {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, if j = i ∧ k = l then f i j k l else 0) =
      ∑ i, ∑ k, f i i k k := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [eq_self, true_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · exact fun j _ hj => Finset.sum_eq_zero fun k _ =>
      Finset.sum_eq_zero fun l _ => ite_eq_right (fun he => hj he.1)
  · simp

private theorem plateChild_productTrace {α κ : Type*} [Fintype α] [Nonempty α] [Fintype κ]
    {n : ℕ} [NeZero n] (U : α → Matrix (Fin n) (Fin n) ℂ)
    (hunit : ∀ a, U a ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hfirst : ∀ r i j, uniformEntryCorrelation U r r i j = if i = j then (n : ℂ)⁻¹ else 0)
    (hsecond : uniformTwoCopyMoment U = fourierPairKernel n ^ 3)
    (g : Fin n → ℝ) (J : Matrix κ (Fin n) ℂ)
    (hJ : Jᴴ * J = Matrix.diagonal (fun r => (g r : ℂ)))
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    uniformAverage (fun a =>
      Matrix.trace ((J * U a * X * (J * U a)ᴴ) * (J * U a * Y * (J * U a)ᴴ)ᴴ)) =
      ((plateMean g : ℂ) ^ 2 - (plateVariance (plateCentered g) : ℂ) / n) * Matrix.trace (X * Yᴴ) +
        (plateVariance (plateCentered g) : ℂ) * (Matrix.trace X * conj (Matrix.trace Y)) +
        ∑ i, ∑ j, (plateCovarianceCorrection (plateCentered g) ((j.val : ℤ) - i.val) : ℂ) *
          (X i i * conj (Y j j)) := by
  have hgram (a : α) : (J * U a)ᴴ * (J * U a) = plateObservable g (U a) := by
    simp only [plateObservable, Matrix.conjTranspose_mul, ← hJ, Matrix.mul_assoc]
  simp_rw [plateTrace_child, hgram, plateTrace_four, plateAverage_sum, plateAverage_mul_const,
    plateObservable_product U hunit hfirst hsecond g, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib]
  rw [plateSum_straight, plateSum_swapped]
  let ν : ℂ := plateVariance (plateCentered g)
  let p : ℂ := plateMean g
  have htrace : Matrix.trace (X * Yᴴ) = ∑ i, ∑ j, X i j * conj (Y i j) := rfl
  have hsame :
      (∑ i, ∑ j, (X i j * conj (Y i j)) * (p ^ 2 - ν / n)) =
        (p ^ 2 - ν / n) * Matrix.trace (X * Yᴴ) := by
    rw [htrace]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hswap :
      (∑ i, ∑ j, (X i i * conj (Y j j)) *
        (ν + (plateCovarianceCorrection (plateCentered g) ((j.val : ℤ) - i.val) : ℂ))) =
        ν * (Matrix.trace X * conj (Matrix.trace Y)) +
          ∑ i, ∑ j, (plateCovarianceCorrection (plateCentered g) ((j.val : ℤ) - i.val) : ℂ) *
            (X i i * conj (Y j j)) := by
    simp only [Matrix.trace, Matrix.diag, map_sum]
    rw [Fintype.sum_mul_sum]
    simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hsame, hswap, add_assoc]

private theorem plateCorrection_re_bound {n : ℕ} [NeZero n] (g : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i, ∑ j, (plateCovarianceCorrection g ((j.val : ℤ) - i.val) : ℂ) *
        (X i i * conj (X j j))).re ≤ 2 * plateVariance g * ‖X‖ ^ 2 := by
  let ν := plateVariance g
  let e (i j : Fin n) := plateCovarianceCorrection g ((j.val : ℤ) - i.val)
  let v (i : Fin n) := ‖X i i‖ ^ 2
  have hentry (i j : Fin n) :
      ((e i j : ℂ) * (X i i * conj (X j j))).re ≤ |e i j| * (v i + v j) / 2 := by
    refine (Complex.re_le_norm _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, v]
    have hab : ‖X i i‖ * ‖X j j‖ ≤ (‖X i i‖ ^ 2 + ‖X j j‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖X i i‖ - ‖X j j‖)]
    calc
      _ ≤ |e i j| * ((‖X i i‖ ^ 2 + ‖X j j‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hab (abs_nonneg _)
      _ = _ := by ring
  have hrows (i : Fin n) : (∑ j, |e i j|) ≤ 2 * ν := plateCovarianceCorrection_column_bound g i
  have hcols (j : Fin n) : (∑ i, |e i j|) ≤ 2 * ν := plateCovarianceCorrection_row_bound g j
  have hsum (w : Fin n → ℝ) (hw : ∀ i, w i ≤ 2 * ν) :
      (∑ i, w i * v i) ≤ 2 * ν * ∑ i, v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)
  have hdiag : (∑ i, v i) ≤ ‖X‖ ^ 2 := by
    rw [plateFrobenius_sq]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (fun j _ => sq_nonneg ‖X i j‖) (Finset.mem_univ i)
  simp only [Complex.re_sum]
  calc
    _ ≤ ∑ i, ∑ j, |e i j| * (v i + v j) / 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = ((∑ i, (∑ j, |e i j|) * v i) + (∑ j, (∑ i, |e i j|) * v j)) / 2 := by
      simp only [← Finset.sum_div, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm (f := fun i j => |e i j| * v j)]
    _ ≤ ((2 * ν * ∑ i, v i) + (2 * ν * ∑ j, v j)) / 2 := by
      exact div_le_div_of_nonneg_right
        (add_le_add (hsum _ hrows) (hsum _ hcols)) (by norm_num)
    _ = 2 * ν * ∑ i, v i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiag (mul_nonneg (by norm_num) (plateVariance_nonneg g))

private theorem plateChild_frobenius_body_bound {α κ : Type*}
    [Fintype α] [Nonempty α] [Fintype κ] {n : ℕ} [NeZero n]
    (U : α → Matrix (Fin n) (Fin n) ℂ)
    (hunit : ∀ a, U a ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hfirst : ∀ r i j, uniformEntryCorrelation U r r i j = if i = j then (n : ℂ)⁻¹ else 0)
    (hsecond : uniformTwoCopyMoment U = fourierPairKernel n ^ 3)
    (g : Fin n → ℝ) (J : Matrix κ (Fin n) ℂ)
    (hJ : Jᴴ * J = Matrix.diagonal (fun r => (g r : ℂ)))
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (uniformAverage (fun a => (‖J * U a * X * (J * U a)ᴴ‖ ^ 2 : ℝ))).re ≤
      (plateMean g ^ 2 + 2 * plateVariance (plateCentered g)) * ‖X‖ ^ 2 +
        plateVariance (plateCentered g) * ‖Matrix.trace X‖ ^ 2 := by
  let ν := plateVariance (plateCentered g)
  have hν : 0 ≤ ν := plateVariance_nonneg _
  have hneg : 0 ≤ ν / (n : ℝ) * ‖X‖ ^ 2 := by positivity
  have h := congrArg Complex.re (plateChild_productTrace U hunit hfirst hsecond g J hJ X X)
  simp only [plateTrace_frobenius_sq, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.add_re,
    Complex.ofReal_re] at h
  rw [h]
  linarith [plateCorrection_re_bound (plateCentered g) X]

private def plateIdleBlock {ι κ β : Type*}
    (X : Matrix (ι × β) (κ × β) ℂ) (r s : β) : Matrix ι κ ℂ :=
  Matrix.of fun i j => X (i, r) (j, s)

/-- Partial trace over the body indices, retaining the finite idle system. -/
def platePartialTrace {ι β : Type*} [Fintype ι] (X : Matrix (ι × β) (ι × β) ℂ) :
    Matrix β β ℂ :=
  Matrix.of fun r s => Matrix.trace (plateIdleBlock X r s)

private theorem plateIdleBlock_child {ι κ β : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    (A : Matrix κ ι ℂ) (X : Matrix (ι × β) (ι × β) ℂ) (r s : β) :
    plateIdleBlock ((A ⊗ₖ (1 : Matrix β β ℂ)) * X * (A ⊗ₖ (1 : Matrix β β ℂ))ᴴ) r s =
      A * plateIdleBlock X r s * Aᴴ := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [Matrix.mul_assoc]
  ext i j
  simp only [plateIdleBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, ite_mul, zero_mul, mul_zero,
    mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem plateFrobenius_sq_blocks {ι κ β : Type*} [Fintype ι] [Fintype κ] [Fintype β]
    (X : Matrix (ι × β) (κ × β) ℂ) : ‖X‖ ^ 2 = ∑ r, ∑ s, ‖plateIdleBlock X r s‖ ^ 2 := by
  rw [plateFrobenius_sq, Fintype.sum_prod_type_right]
  simp_rw [Fintype.sum_prod_type_right, plateFrobenius_sq, plateIdleBlock, Matrix.of_apply]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_comm

private theorem plateChild_frobenius_bound {α κ β : Type*}
    [Fintype α] [Nonempty α] [Fintype κ] [Fintype β] [DecidableEq β] {n : ℕ} [NeZero n]
    (U : α → Matrix (Fin n) (Fin n) ℂ)
    (hunit : ∀ a, U a ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hfirst : ∀ r i j, uniformEntryCorrelation U r r i j = if i = j then (n : ℂ)⁻¹ else 0)
    (hsecond : uniformTwoCopyMoment U = fourierPairKernel n ^ 3)
    (g : Fin n → ℝ) (J : Matrix κ (Fin n) ℂ)
    (hJ : Jᴴ * J = Matrix.diagonal (fun r => (g r : ℂ)))
    (X : Matrix (Fin n × β) (Fin n × β) ℂ) :
    (uniformAverage (fun a =>
      (‖((J * U a) ⊗ₖ (1 : Matrix β β ℂ)) * X * ((J * U a) ⊗ₖ (1 : Matrix β β ℂ))ᴴ‖ ^ 2 : ℝ))).re ≤
      (plateMean g ^ 2 + 2 * plateVariance (plateCentered g)) * ‖X‖ ^ 2 +
        plateVariance (plateCentered g) * ‖platePartialTrace X‖ ^ 2 := by
  conv_lhs =>
    enter [1, 1, a]
    rw [plateFrobenius_sq_blocks, Complex.ofReal_sum]
  simp only [Complex.ofReal_sum, plateAverage_sum, Complex.re_sum, plateIdleBlock_child]
  rw [plateFrobenius_sq_blocks X, plateFrobenius_sq (platePartialTrace X)]
  calc
    _ ≤ ∑ r, ∑ s, ((plateMean g ^ 2 + 2 * plateVariance (plateCentered g)) *
        ‖plateIdleBlock X r s‖ ^ 2 + plateVariance (plateCentered g) *
        ‖Matrix.trace (plateIdleBlock X r s)‖ ^ 2) :=
      Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ =>
        plateChild_frobenius_body_bound U hunit hfirst hsecond g J hJ (plateIdleBlock X r s)
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, platePartialTrace, Matrix.of_apply]

/-- The first Hilbert–Schmidt inequality of `sp:V:plates`. The expectation averages the
three uniform chirp settings at the specified port. The contact map has the stated diagonal
Gram matrix on the body, and acts as the identity on any finite idle system. -/
theorem mixer_plate_frobenius_bound_at_port {F : Barrier} {d : Mesh} {R : ℝ} {s₀ s : ℕ}
    (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) (z : Draw t)
    (hs : 0 < s) (hs₀ : s ≤ s₀)
    {κ β : Type*} [Fintype κ] [Fintype β] [DecidableEq β]
    (g : Fin (D d R s) → ℝ) (J : Matrix κ (Fin (D d R s)) ℂ)
    (hJ : Jᴴ * J = Matrix.diagonal (fun r => (g r : ℂ)))
    (X : Matrix (Fin (D d R s) × β) (Fin (D d R s) × β) ℂ) :
    let U (a : Fin 3 → Fin 4 → Fin t.modulus) :=
      mixer t u (Function.update z u (a, (z u).2)) s
    (uniformAverage (fun a =>
      (‖((J * U a) ⊗ₖ (1 : Matrix β β ℂ)) * X * ((J * U a) ⊗ₖ (1 : Matrix β β ℂ))ᴴ‖ ^ 2 : ℝ))).re ≤
      (plateMean g ^ 2 + 2 * plateVariance (plateCentered g)) * ‖X‖ ^ 2 +
        plateVariance (plateCentered g) * ‖platePartialTrace X‖ ^ 2 := by
  let _ := plateDimension_neZero d R s
  obtain ⟨k, hk, _, _⟩ := t.layers
  have hm : 0 < t.modulus := by rw [hk]; exact pow_pos (by decide) _
  let _ : Nonempty (Fin 3 → Fin 4 → Fin t.modulus) := ⟨fun _ _ => ⟨0, hm⟩⟩
  exact plateChild_frobenius_bound _ (fun a => mixer_unitary t u (Function.update z u (a, (z u).2)) s)
    (fun r i j => by
      simpa only [eq_self, true_and] using mixer_entryCorrelation_at_port t hR u z hs hs₀ r r i j)
    (mixer_twoCopyMoment_at_port t hR u z hs hs₀) g J hJ X

/-- The body-only form of the same plate estimate, with an ordinary matrix trace. -/
theorem mixer_plate_frobenius_body_bound_at_port {F : Barrier} {d : Mesh} {R : ℝ} {s₀ s : ℕ}
    (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) (z : Draw t)
    (hs : 0 < s) (hs₀ : s ≤ s₀) {κ : Type*} [Fintype κ]
    (g : Fin (D d R s) → ℝ) (J : Matrix κ (Fin (D d R s)) ℂ)
    (hJ : Jᴴ * J = Matrix.diagonal (fun r => (g r : ℂ)))
    (X : Matrix (Fin (D d R s)) (Fin (D d R s)) ℂ) :
    let U (a : Fin 3 → Fin 4 → Fin t.modulus) :=
      mixer t u (Function.update z u (a, (z u).2)) s
    (uniformAverage (fun a => (‖J * U a * X * (J * U a)ᴴ‖ ^ 2 : ℝ))).re ≤
      (plateMean g ^ 2 + 2 * plateVariance (plateCentered g)) * ‖X‖ ^ 2 +
        plateVariance (plateCentered g) * ‖Matrix.trace X‖ ^ 2 := by
  let _ := plateDimension_neZero d R s
  have hm : 0 < t.modulus := Nat.zero_lt_of_lt t.layers.choose_spec.2.1
  let _ : Nonempty (Fin 3 → Fin 4 → Fin t.modulus) := ⟨fun _ _ => ⟨0, hm⟩⟩
  exact plateChild_frobenius_body_bound _
    (fun a => mixer_unitary t u (Function.update z u (a, (z u).2)) s)
    (fun r i j => by
      simpa only [eq_self, true_and] using mixer_entryCorrelation_at_port t hR u z hs hs₀ r r i j)
    (mixer_twoCopyMoment_at_port t hR u z hs hs₀) g J hJ X

end QG.Scalar.Records
