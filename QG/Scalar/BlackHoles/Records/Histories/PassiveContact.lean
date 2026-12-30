import QG.ScalarModel.BlackHoles.Contacts
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpin
import Mathlib.Algebra.Polynomial.Coeff

/-! The literal two-input coefficient in the normalized symmetric word basis. -/

noncomputable section
open scoped Classical BigOperators ComplexConjugate

namespace QG.Scalar.Records
open QG.ScalarModel.BH.Driven QG.Scalar.Binding.MovingSpin Polynomial

private def wordOccupation {N : ℕ} (w : QG.Scalar.Binding.MovingSpin.Word N) : ℕ :=
  ∑ i, (w i).val

private theorem zeros_add_occupation {N : ℕ} (w : QG.Scalar.Binding.MovingSpin.Word N) :
    (Finset.univ.filter (fun i => w i = 0)).card + wordOccupation w = N := by
  rw [Finset.card_filter, wordOccupation, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin N, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      generalize w i = j
      fin_cases j <;> decide
    _ = N := by simp

private def occupationPolynomial {N : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ) (w : QG.Scalar.Binding.MovingSpin.Word N) :
    Polynomial ℂ :=
  ∏ i, (C (U 0 (w i)) + C (U 1 (w i)) * X)

private theorem occupationPolynomial_coeff {N : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ)
    (w : QG.Scalar.Binding.MovingSpin.Word N) (k : ℕ) :
    (occupationPolynomial U w).coeff k =
      ∑ v : QG.Scalar.Binding.MovingSpin.Word N, if wordOccupation v = k then wordMatrix N U v w else 0 := by
  have hsum (i : Fin N) : C (U 0 (w i)) + C (U 1 (w i)) * X =
      ∑ j : Fin 2, C (U j (w i)) * X ^ j.val := by
    simp [Fin.sum_univ_two]
  simp_rw [occupationPolynomial, hsum, Fintype.prod_sum]
  rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
    coeff_C_mul_X_pow, wordOccupation, wordMatrix]
  simp only [eq_comm (a := k)]

private theorem magnetic_count (N : ℕ) (k : Weight N) :
    (Finset.univ.filter (fun w : QG.Scalar.Binding.MovingSpin.Word N =>
      (Finset.univ.filter (fun i => w i = 0)).card = k.val)).card =
      N.choose (N - k.val) := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := fun _ _ => 1
  have hp : occupationPolynomial U (fun _ : Fin N => 0) = (X + 1) ^ N := by
    simp [occupationPolynomial, U, add_comm]
  have h := occupationPolynomial_coeff U (fun _ : Fin N => 0) (N - k.val)
  rw [hp, coeff_X_add_one_pow] at h
  have hword (w : QG.Scalar.Binding.MovingSpin.Word N) : wordMatrix N U w (fun _ => 0) = 1 := by
    simp [wordMatrix, U]
  simp only [hword, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have heq (w : QG.Scalar.Binding.MovingSpin.Word N) :
      wordOccupation w = N - k.val ↔ (Finset.univ.filter (fun i => w i = 0)).card = k.val := by
    have hk := Nat.le_of_lt_succ k.isLt
    have hw := zeros_add_occupation w
    omega
  simp_rw [heq] at h
  exact_mod_cast h.symm

private theorem magneticBasis_apply_occupation {N : ℕ} (v : QG.Scalar.Binding.MovingSpin.Word N) (k : Weight N) :
    magneticBasis N v k = if wordOccupation v = N - k.val then
      (↑(Real.sqrt (N.choose (N - k.val) : ℝ)) : ℂ)⁻¹ else 0 := by
  change (if v ∈ Finset.univ.filter (fun w : QG.Scalar.Binding.MovingSpin.Word N =>
      (Finset.univ.filter (fun i => w i = 0)).card = k.val) then
        (↑(Real.sqrt (((Finset.univ.filter (fun w : QG.Scalar.Binding.MovingSpin.Word N =>
          (Finset.univ.filter (fun i => w i = 0)).card = k.val)).card : ℕ) : ℝ)) : ℂ)⁻¹
      else 0) = _
  rw [magnetic_count]
  have hv := zeros_add_occupation v
  have hk := Nat.le_of_lt_succ k.isLt
  have heq : (Finset.univ.filter (fun i => v i = 0)).card = k.val ↔
      wordOccupation v = N - k.val := by omega
  simp [heq]

private theorem coeff_linear_pow (x y : ℂ) (n a : ℕ) :
    ((C x + C y * X) ^ n).coeff a = (n.choose a : ℂ) * y ^ a * x ^ (n-a) := by
  rw [add_comm, add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  have hterm (i : ℕ) :
      (((C y * X) ^ i) * (C x) ^ (n - i) * (n.choose i : Polynomial ℂ)).coeff a =
        if a = i then (n.choose i : ℂ) * y ^ i * x ^ (n-i) else 0 := by
    rw [mul_pow, ← map_pow, ← map_pow, ← C_eq_natCast]
    have hp : C (y ^ i) * X ^ i * C (x ^ (n - i)) * C (n.choose i : ℂ) =
        C ((n.choose i : ℂ) * y ^ i * x ^ (n-i)) * X ^ i := by
      simp only [map_mul]
      ring
    rw [hp, coeff_C_mul_X_pow]
  simp_rw [hterm, eq_comm (a := a), Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with ha
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < a), Nat.cast_zero, zero_mul, zero_mul]

private def splitInput (n m : ℕ) : QG.Scalar.Binding.MovingSpin.Word (n + m) :=
  Fin.append (fun _ : Fin n => 0) (fun _ : Fin m => 1)

private theorem splitInput_occupation (n m : ℕ) : wordOccupation (splitInput n m) = m := by
  rw [wordOccupation, Fin.sum_univ_add]
  simp [splitInput]

private theorem splitInput_coeff (U : Matrix (Fin 2) (Fin 2) ℂ) (n m k : ℕ) :
    (occupationPolynomial U (splitInput n m)).coeff k =
      ∑ a ∈ Finset.range (min n k + 1),
        if k-a ≤ m then
          (n.choose a : ℂ)*(m.choose (k-a):ℂ)*
          U 1 0^a*U 0 0^(n-a)*U 1 1^(k-a)*U 0 1^(m-(k-a))
        else 0 := by
  rw [occupationPolynomial, Fin.prod_univ_add]
  simp only [splitInput, Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_linear_pow]
  let term (a : ℕ) :=
    ((n.choose a : ℂ) * U 1 0 ^ a * U 0 0 ^ (n-a)) *
      ((m.choose (k-a) : ℂ) * U 1 1 ^ (k-a) * U 0 1 ^ (m-(k-a)))
  symm
  calc
    _ = ∑ a ∈ Finset.range (min n k + 1), term a := by
      apply Finset.sum_congr rfl
      intro a _
      split_ifs with h
      · unfold term
        ring
      · simp [term, Nat.choose_eq_zero_of_lt (by omega : m < k-a)]
    _ = ∑ a ∈ Finset.range (k+1), term a := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_
      intro a ha hnot
      have hn : n < a := by
        simp only [Finset.mem_range] at ha hnot
        omega
      simp [term, Nat.choose_eq_zero_of_lt hn]


private theorem occupation_ratio {n m k : ℕ} (hk : k ≤ n + m) :
    ((n + m).choose m : ℝ) / ((n + m).choose k : ℝ) =
      (↑(n + m - k).factorial * ↑k.factorial : ℝ) / (↑n.factorial * ↑m.factorial) := by
  have hm : m ≤ n + m := by omega
  rw [Nat.cast_choose ℝ hm, Nat.cast_choose ℝ hk, show n + m - m = n by omega]
  have hn' : (n.factorial : ℝ) ≠ 0 := by positivity
  have hm' : (m.factorial : ℝ) ≠ 0 := by positivity
  have hk' : (k.factorial : ℝ) ≠ 0 := by positivity
  have hl' : ((n + m - k).factorial : ℝ) ≠ 0 := by positivity
  have hN' : ((n + m).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The two-input coefficient agrees with the normalized symmetric power,
with weights counting occupation of the first mode. -/
theorem passive_eq_symmetricPower (U : Matrix (Fin 2) (Fin 2) ℂ) (n m k : ℕ)
    (hk : k ≤ n + m) :
    passive U n m k = symmetricPower (n + m) U
      ⟨n + m - k, by omega⟩ ⟨n, by omega⟩ := by
  let N := n + m
  let v := splitInput n m
  let i : Weight N := ⟨n, by dsimp [N]; omega⟩
  let o : Weight N := ⟨N - k, by omega⟩
  let A : ℂ := (Real.sqrt (N.choose m : ℝ) : ℂ)
  let B : ℂ := (Real.sqrt (N.choose k : ℝ) : ℂ)
  have hA : A ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos ?_))).ne'
    dsimp [N]
    omega
  have hvo (q : Weight N) : wordOccupation v = N - q.val ↔ q = i := by
    rw [splitInput_occupation, Fin.ext_iff]
    have hq := Nat.le_of_lt_succ q.isLt
    dsimp [i, N] at *
    omega
  have hb (q : Weight N) : star (magneticBasis N v q) = if q = i then A⁻¹ else 0 := by
    simp only [magneticBasis_apply_occupation, hvo]
    by_cases h : q = i
    · subst q
      simp [A, N, i]
    · simp [h]
  have hNko : N - o.val = k := by dsimp [o, N]; omega
  have h := congrArg Matrix.conjTranspose (symmetricPower_intertwines N U.conjTranspose)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, symmetricPower_conjTranspose,
    Matrix.conjTranspose_conjTranspose, wordMatrix_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at h
  have hentry := congrArg (fun M : Matrix (Weight N) (QG.Scalar.Binding.MovingSpin.Word N) ℂ => M o v) h
  have hcoef : symmetricPower N U o i * A⁻¹ = B⁻¹ * (occupationPolynomial U v).coeff k := by
    rw [Matrix.mul_apply, Matrix.mul_apply] at hentry
    simp only [Matrix.conjTranspose_apply, hb, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at hentry
    rw [hentry, occupationPolynomial_coeff, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [magneticBasis_apply_occupation, hNko]
    by_cases hw : wordOccupation w = k <;> simp [hw, B, N]
  have hscale : (↑(Real.sqrt ((↑(n + m - k).factorial * ↑k.factorial : ℝ) /
      (↑n.factorial * ↑m.factorial))) : ℂ) = A / B := by
    rw [← occupation_ratio hk, Real.sqrt_div (Nat.cast_nonneg _), Complex.ofReal_div]
  change passive U n m k = symmetricPower N U o i
  rw [passive, hscale, ← splitInput_coeff]
  apply (mul_right_cancel₀ (inv_ne_zero hA))
  rw [hcoef]
  field_simp [hA]
  all_goals ring

/-- Rows and columns are indexed by the external occupation at fixed total. -/
def passiveMatrix (U : Matrix (Fin 2) (Fin 2) ℂ) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  fun k m => passive U (N - m.val) m.val k.val

/-- The literal fixed-total passive matrix has identity column Gram matrix. -/
theorem passiveMatrix_gram (U : Matrix (Fin 2) (Fin 2) ℂ) (N : ℕ)
    (hU : U.conjTranspose * U = 1) :
    (passiveMatrix U N).conjTranspose * passiveMatrix U N = 1 := by
  have hentry : passiveMatrix U N = (symmetricPower N U).submatrix Fin.revPerm Fin.revPerm := by
    ext k m
    have hk := Nat.le_of_lt_succ k.isLt
    have hm := Nat.le_of_lt_succ m.isLt
    have hNm : N - m.val + m.val = N := Nat.sub_add_cancel hm
    change passive U (N - m.val) m.val k.val = symmetricPower N U k.rev m.rev
    have hgeneral (n m L k : ℕ) (hL : n + m = L) (hn : n ≤ L) (hk : k ≤ L) :
        passive U n m k = symmetricPower L U ⟨L-k, by omega⟩ ⟨n, by omega⟩ := by
      subst L
      exact passive_eq_symmetricPower U n m k hk
    rw [hgeneral _ _ _ _ hNm (Nat.sub_le _ _) hk]
    congr 1 <;> apply Fin.ext <;> simp [Fin.val_rev]
  rw [hentry, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    symmetricPower_unitary N U hU, Matrix.submatrix_one_equiv]

end QG.Scalar.Records
