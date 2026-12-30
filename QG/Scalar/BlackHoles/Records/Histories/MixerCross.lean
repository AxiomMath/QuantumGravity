import QG.Scalar.BlackHoles.Records.Histories.ContactMoment

/-! The mixed fourth moment at distinct energies, with the same chirp draw. -/

noncomputable section
open scoped Classical ComplexConjugate Matrix Kronecker

namespace QG.Scalar.Records
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven

private theorem crossCis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem crossCis_mul_conj (a b : ℝ) : cis a * conj (cis b) = cis (a - b) := by
  rw [cis, cis, cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add]
  push_cast
  congr 1
  ring

private def crossCharacter {m : ℕ} (c : Fin 4 → ℤ) (a : Fin 4 → Fin m) : ℂ :=
  cis (2 * Real.pi * (∑ j, (c j : ℝ) * ((a j).val : ℝ)) / m)

private theorem crossCharacter_average_zero {m : ℕ} (hm : 0 < m) (c : Fin 4 → ℤ)
    (i : Fin 4) (h : ¬ (m : ℤ) ∣ c i) :
    uniformAverage (crossCharacter (m := m) c) = 0 := by
  let e := Fin.insertNthEquiv (fun _ : Fin 4 => Fin m) i
  unfold uniformAverage
  rw [← Equiv.sum_comp e (crossCharacter (m := m) c), Fintype.sum_prod_type, Finset.sum_comm]
  let offset (b : Fin 3 → Fin m) : ℝ :=
    2 * Real.pi * ((∑ j, (c (i.succAbove j) : ℝ) * ((b j).val : ℝ)) - (c i : ℝ)) / m
  have hterm (k : Fin m) (b : Fin 3 → Fin m) :
      crossCharacter c (e (k, b)) =
        cis (offset b) * cis (2 * Real.pi * (c i : ℝ) * ((k.val : ℝ) + 1) / m) := by
    rw [crossCharacter, Fin.sum_univ_succAbove _ i, ← crossCis_add]
    simp only [e, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    congr 1
    dsimp only [offset]
    ring
  simp only [hterm, ← Finset.mul_sum, sum_fourier_character hm, ite_eq_right h, mul_zero,
    Finset.sum_const_zero]

private def crossDifference {n : ℕ} (j j' : Fin n) : ℤ := (j.val : ℤ) - j'.val

private def crossDifferenceSq {n : ℕ} (j j' : Fin n) : ℤ :=
  ((j.val : ℤ) + 1) ^ 2 - ((j'.val : ℤ) + 1) ^ 2

private def crossCoefficients {n n' : ℕ} (s r : ℕ) (j j' : Fin n) (k k' : Fin n') : Fin 4 → ℤ :=
  ![crossDifference j j' + crossDifference k k',
    (s : ℤ) * crossDifference j j' + (r : ℤ) * crossDifference k k',
    crossDifferenceSq j j' + crossDifferenceSq k k',
    (s : ℤ) * crossDifferenceSq j j' + (r : ℤ) * crossDifferenceSq k k']

private theorem crossChirp_eq_character {n n' m : ℕ} (s r : ℕ) (a : Fin 4 → Fin m)
    (j j' : Fin n) (k k' : Fin n') :
    (chirp s a (j.val + 1) * conj (chirp s a (j'.val + 1))) *
      (chirp r a (k.val + 1) * conj (chirp r a (k'.val + 1))) =
        crossCharacter (crossCoefficients s r j j' k k') a := by
  simp only [chirp, crossCis_mul_conj, ← crossCis_add, crossCharacter, crossCoefficients]
  congr 1
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    crossDifference, crossDifferenceSq]
  push_cast
  ring

private theorem crossDifference_abs_le {n N : ℕ} (hn : n ≤ N) (j j' : Fin n) :
    |crossDifference j j'| ≤ (N : ℤ) := by
  unfold crossDifference
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- At distinct energies the shared chirp coefficients enforce each equality of
the two column labels separately. The modulus need only rule out wrap in the
unweighted and energy-weighted first powers. -/
theorem chirp_cross_average {n n' N S m s r : ℕ} (hn : n ≤ N) (hn' : n' ≤ N)
    (hs : s ≤ S) (hr : r ≤ S) (hm : 2 * (1 + S) * N < m) (hne : s ≠ r)
    (j j' : Fin n) (k k' : Fin n') :
    uniformAverage (fun a : Fin 4 → Fin m =>
      (chirp s a (j.val + 1) * conj (chirp s a (j'.val + 1))) *
      (chirp r a (k.val + 1) * conj (chirp r a (k'.val + 1)))) =
      if j = j' ∧ k = k' then 1 else 0 := by
  let x := crossDifference j j'
  let y := crossDifference k k'
  let c := crossCoefficients s r j j' k k'
  have hmpos := Nat.zero_lt_of_lt hm
  have hmod : 2 * (1 + (S : ℤ)) * (N : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hx : |x| ≤ (N : ℤ) := crossDifference_abs_le hn j j'
  have hy : |y| ≤ (N : ℤ) := crossDifference_abs_le hn' k k'
  have h0 : |c 0| < (m : ℤ) := by
    change |x + y| < _
    have hh := (abs_add_le x y).trans (add_le_add hx hy)
    have hnonneg : 0 ≤ (S : ℤ) * (N : ℤ) := by positivity
    linarith
  have h1 : |c 1| < (m : ℤ) := by
    change |(s : ℤ) * x + (r : ℤ) * y| < _
    have hxs : |(s : ℤ) * x| ≤ (S : ℤ) * N := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg s)]
      exact mul_le_mul (by exact_mod_cast hs) hx (abs_nonneg _) (Int.natCast_nonneg S)
    have hyr : |(r : ℤ) * y| ≤ (S : ℤ) * N := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg r)]
      exact mul_le_mul (by exact_mod_cast hr) hy (abs_nonneg _) (Int.natCast_nonneg S)
    have hh := (abs_add_le ((s : ℤ) * x) ((r : ℤ) * y)).trans (add_le_add hxs hyr)
    have hnonneg : 0 ≤ (N : ℤ) := Int.natCast_nonneg N
    linarith
  by_cases he : j = j' ∧ k = k'
  · obtain ⟨rfl, rfl⟩ := he
    let _ : Nonempty (Fin 4 → Fin m) := ⟨fun _ => ⟨0, hmpos⟩⟩
    simp only [chirp, crossCis_mul_conj, sub_self]
    simp [cis, stepAverage_const]
  · rw [ite_eq_right he]
    simp only [crossChirp_eq_character]
    change uniformAverage (crossCharacter (m := m) c) = 0
    by_cases hdiv0 : (m : ℤ) ∣ c 0
    · by_cases hdiv1 : (m : ℤ) ∣ c 1
      · exfalso
        have hz0 : x + y = 0 := Int.eq_zero_of_abs_lt_dvd hdiv0 h0
        have hz1 : (s : ℤ) * x + (r : ℤ) * y = 0 := Int.eq_zero_of_abs_lt_dvd hdiv1 h1
        have hprod : ((s : ℤ) - r) * x = 0 := by linear_combination hz1 - (r : ℤ) * hz0
        have hsr : (s : ℤ) - r ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast hne)
        have hzx : x = 0 := (mul_eq_zero.mp hprod).resolve_left hsr
        have hzy : y = 0 := by omega
        apply he
        change (j.val : ℤ) - j'.val = 0 at hzx
        change (k.val : ℤ) - k'.val = 0 at hzy
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      · exact crossCharacter_average_zero hmpos c 1 hdiv1
    · exact crossCharacter_average_zero hmpos c 0 hdiv0

private theorem crossModulus_dimension {N S m : ℕ} (hm : 2 * (1 + S) * N < m) : N ≤ m :=
  (Nat.le_mul_of_pos_left N (by positivity)).trans hm.le

private theorem crossLayer_entryCorrelation {n n' N S m s r : ℕ} (hn : n ≤ N) (hn' : n' ≤ N)
    (hs : s ≤ S) (hr : r ≤ S) (hm : 2 * (1 + S) * N < m) (hne : s ≠ r)
    (i i' j j' : Fin n) (k k' l l' : Fin n') :
    uniformAverage (fun a : Fin 4 → Fin m =>
      (fourierChirpLayer n s a i j * conj (fourierChirpLayer n s a i' j')) *
      (fourierChirpLayer n' r a k l * conj (fourierChirpLayer n' r a k' l'))) =
      uniformEntryCorrelation (fourierChirpLayer n s (m := m)) i i' j j' *
        uniformEntryCorrelation (fourierChirpLayer n' r (m := m)) k k' l l' := by
  let C := (fourier n i j * conj (fourier n i' j')) * (fourier n' k l * conj (fourier n' k' l'))
  have hterm (a : Fin 4 → Fin m) :
      (fourierChirpLayer n s a i j * conj (fourierChirpLayer n s a i' j')) *
      (fourierChirpLayer n' r a k l * conj (fourierChirpLayer n' r a k' l')) =
      C * ((chirp s a (j.val + 1) * conj (chirp s a (j'.val + 1))) *
        (chirp r a (l.val + 1) * conj (chirp r a (l'.val + 1)))) := by
    simp only [fourierChirpLayer, Matrix.mul_diagonal, Matrix.of_apply, map_mul, C]
    ring
  simp only [hterm, stepAverage_mul_left, chirp_cross_average hn hn' hs hr hm hne,
    fourierChirpLayer_entryCorrelation (hn.trans (crossModulus_dimension hm)),
    fourierChirpLayer_entryCorrelation (hn'.trans (crossModulus_dimension hm))]
  by_cases hj : j = j' <;> by_cases hl : l = l' <;> simp [C, hj, hl]

/-- Entrywise uniform average of a finite matrix family. -/
def uniformMatrixAverage {α ι : Type*} [Fintype α] (X : α → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => uniformAverage (fun a => X a i j)

private theorem crossAverage_prod {α β : Type*} [Fintype α] [Fintype β] (f : α → ℂ) (g : β → ℂ) :
    uniformAverage (fun a : α × β => f a.1 * g a.2) = uniformAverage f * uniformAverage g := by
  simp only [uniformAverage, Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private theorem uniformMatrixAverage_mul {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (X : α → Matrix ι ι ℂ) (Y : β → Matrix ι ι ℂ) :
    uniformMatrixAverage (fun a : α × β => X a.1 * Y a.2) =
      uniformMatrixAverage X * uniformMatrixAverage Y := by
  ext i j
  simp only [uniformMatrixAverage, Matrix.of_apply, Matrix.mul_apply, stepAverage_sum]
  exact Finset.sum_congr rfl fun q _ => crossAverage_prod (fun a => X a i q) (fun b => Y b q j)

private theorem uniformMatrixAverage_equiv {α β ι : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (X : β → Matrix ι ι ℂ) : uniformMatrixAverage (fun a => X (e a)) = uniformMatrixAverage X := by
  ext i j
  simp only [uniformMatrixAverage, Matrix.of_apply, uniformAverage]
  rw [Fintype.card_congr e, Equiv.sum_comp e (fun b => X b i j)]

private theorem uniformMatrixAverage_three {α ι : Type*} [Fintype α] [Fintype ι] (X : α → Matrix ι ι ℂ) :
    uniformMatrixAverage (fun a : Fin 3 → α => X (a 2) * X (a 1) * X (a 0)) =
      (uniformMatrixAverage X * uniformMatrixAverage X) * uniformMatrixAverage X := by
  let e : (α × α) × α ≃ (Fin 3 → α) :=
    { toFun := fun p => ![p.2, p.1.2, p.1.1]
      invFun := fun a => ((a 2, a 1), a 0)
      left_inv := fun _ => rfl
      right_inv := fun a => by
        funext k
        fin_cases k <;> rfl }
  rw [← uniformMatrixAverage_equiv e]
  change uniformMatrixAverage (fun p : (α × α) × α => (X p.1.1 * X p.1.2) * X p.2) = _
  rw [uniformMatrixAverage_mul (fun p : α × α => X p.1 * X p.2) X, uniformMatrixAverage_mul X X]

private def crossCorrelationMatrix {ι : Type*} (A : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  A ⊗ₖ A.map (starRingEnd ℂ)

private theorem crossCorrelationMatrix_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    crossCorrelationMatrix (A * B) = crossCorrelationMatrix A * crossCorrelationMatrix B := by
  simp only [crossCorrelationMatrix, Matrix.mul_kronecker_mul, Matrix.map_mul]

private theorem crossMixed_three {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    (X : α → Matrix ι ι ℂ) (Y : α → Matrix κ κ ℂ)
    (h : uniformMatrixAverage (fun a => X a ⊗ₖ Y a) = uniformMatrixAverage X ⊗ₖ uniformMatrixAverage Y) :
    uniformMatrixAverage (fun a : Fin 3 → α =>
      (X (a 2) * X (a 1) * X (a 0)) ⊗ₖ (Y (a 2) * Y (a 1) * Y (a 0))) =
      uniformMatrixAverage (fun a : Fin 3 → α => X (a 2) * X (a 1) * X (a 0)) ⊗ₖ
        uniformMatrixAverage (fun a : Fin 3 → α => Y (a 2) * Y (a 1) * Y (a 0)) := by
  have he (a : Fin 3 → α) :
      (X (a 2) * X (a 1) * X (a 0)) ⊗ₖ (Y (a 2) * Y (a 1) * Y (a 0)) =
        ((X (a 2) ⊗ₖ Y (a 2)) * (X (a 1) ⊗ₖ Y (a 1))) * (X (a 0) ⊗ₖ Y (a 0)) := by
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  simp only [he]
  let Z (a : α) := X a ⊗ₖ Y a
  change uniformMatrixAverage (fun a : Fin 3 → α => Z (a 2) * Z (a 1) * Z (a 0)) = _
  rw [uniformMatrixAverage_three Z, show uniformMatrixAverage Z = _ from h,
    uniformMatrixAverage_three X, uniformMatrixAverage_three Y]
  simp only [Matrix.mul_kronecker_mul]

/-- The mixed entry correlation factors through the marginal correlations
after all three layers, even though both levels use the same coefficient tuples. -/
theorem threeFourierChirpLayers_cross_entryCorrelation {n n' N S m s r : ℕ}
    (hn : n ≤ N) (hn' : n' ≤ N) (hs : s ≤ S) (hr : r ≤ S)
    (hm : 2 * (1 + S) * N < m) (hne : s ≠ r)
    (i i' j j' : Fin n) (k k' l l' : Fin n') :
    uniformAverage (fun a : Fin 3 → Fin 4 → Fin m =>
      (threeFourierChirpLayers n s a i j * conj (threeFourierChirpLayers n s a i' j')) *
      (threeFourierChirpLayers n' r a k l * conj (threeFourierChirpLayers n' r a k' l'))) =
      uniformEntryCorrelation (threeFourierChirpLayers n s (m := m)) i i' j j' *
        uniformEntryCorrelation (threeFourierChirpLayers n' r (m := m)) k k' l l' := by
  let X := fun a => crossCorrelationMatrix (fourierChirpLayer n s (m := m) a)
  let Y := fun a => crossCorrelationMatrix (fourierChirpLayer n' r (m := m) a)
  have h : uniformMatrixAverage (fun a => X a ⊗ₖ Y a) = uniformMatrixAverage X ⊗ₖ uniformMatrixAverage Y := by
    funext ij kl
    exact crossLayer_entryCorrelation hn hn' hs hr hm hne
      ij.1.1 ij.1.2 kl.1.1 kl.1.2 ij.2.1 ij.2.2 kl.2.1 kl.2.2
  have he := congrArg
    (fun A : Matrix ((Fin n × Fin n) × (Fin n' × Fin n')) ((Fin n × Fin n) × (Fin n' × Fin n')) ℂ =>
      A ((i, i'), (k, k')) ((j, j'), (l, l'))) (crossMixed_three X Y h)
  simp only [X, Y, ← crossCorrelationMatrix_mul] at he
  exact he

private theorem schedule_cross_modulus {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
    (t : Schedule F d R s₀) : 2 * (1 + s₀) * D d R s₀ < t.modulus := by
  obtain ⟨_, _, h, _⟩ := t.layers
  have hsq : D d R s₀ ≤ D d R s₀ ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
  apply lt_of_le_of_lt _ h
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : (2 : ℕ) ≤ 32)) hsq

/-- The two-energy rule at a canonical port. The same chirp draw is inserted
into both mixers. The formula includes the deterministic level-zero mixer. -/
theorem mixer_cross_entryCorrelation_at_port {F : Barrier} {d : Mesh} {R : ℝ} {s₀ s r : ℕ}
    (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) (z : Draw t)
    (hs : s ≤ s₀) (hr : r ≤ s₀) (hne : s ≠ r)
    (i i' j j' : Fin (D d R s)) (k k' l l' : Fin (D d R r)) :
    let U (a : Fin 3 → Fin 4 → Fin t.modulus) := mixer t u (Function.update z u (a, (z u).2)) s
    let V (a : Fin 3 → Fin 4 → Fin t.modulus) := mixer t u (Function.update z u (a, (z u).2)) r
    uniformAverage (fun a => (U a i j * conj (U a i' j')) * (V a k l * conj (V a k' l'))) =
      uniformEntryCorrelation U i i' j j' * uniformEntryCorrelation V k k' l l' := by
  dsimp only
  have hm := Nat.zero_lt_of_lt (schedule_cross_modulus t)
  let _ : Nonempty (Fin 3 → Fin 4 → Fin t.modulus) := ⟨fun _ _ => ⟨0, hm⟩⟩
  rcases Nat.eq_zero_or_pos s with rfl | hspos
  · simp only [mixer, eq_self, ite_true, uniformEntryCorrelation, stepAverage_mul_left, stepAverage_const]
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp only [mixer, eq_self, ite_true, uniformEntryCorrelation, stepAverage_const]
    conv_lhs =>
      enter [1, a]
      rw [mul_comm]
    rw [stepAverage_mul_left, mul_comm]
  simpa only [mixer_eq_threeFourierChirpLayers t u _ hspos, mixer_eq_threeFourierChirpLayers t u _ hrpos,
    Function.update_self] using
    threeFourierChirpLayers_cross_entryCorrelation (dimension_mono d hR hs) (dimension_mono d hR hr)
      hs hr (schedule_cross_modulus t) hne i i' j j' k k' l l'

/-- The single-energy one-copy correlation, including the one-dimensional
deterministic mixer at the bottom of the schedule. -/
theorem mixer_entryCorrelation_at_port_all_levels {F : Barrier} {d : Mesh} {R : ℝ} {s₀ s : ℕ}
    (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) (z : Draw t)
    (hs : s ≤ s₀) (i i' j j' : Fin (D d R s)) :
    uniformEntryCorrelation (fun a : Fin 3 → Fin 4 → Fin t.modulus =>
      mixer t u (Function.update z u (a, (z u).2)) s) i i' j j' =
      if i = i' ∧ j = j' then (D d R s : ℂ)⁻¹ else 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | hspos
  · have : Subsingleton (Fin (D d R 0)) := by rw [zeroLevel]; infer_instance
    have hm := Nat.zero_lt_of_lt (schedule_cross_modulus t)
    let _ : Nonempty (Fin 3 → Fin 4 → Fin t.modulus) := ⟨fun _ _ => ⟨0, hm⟩⟩
    rw [ite_eq_left ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩]
    simp [uniformEntryCorrelation, mixer, Subsingleton.elim i j,
      Subsingleton.elim i' j', stepAverage_const, zeroLevel]
  · exact mixer_entryCorrelation_at_port t hR u z hspos hs i i' j j'

private theorem crossAverage_conj {α : Type*} [Fintype α] (f : α → ℂ) :
    uniformAverage (fun a => conj (f a)) = conj (uniformAverage f) := by
  simp only [uniformAverage, map_mul, map_inv₀, Complex.conj_natCast, map_sum]

private theorem crossConjugate_apply {ι κ : Type*} [Fintype ι]
    (A : Matrix κ ι ℂ) (X : Matrix ι ι ℂ) (b c : κ) :
    (A * X * Aᴴ) b c = ∑ p : ι × ι, X p.1 p.2 * (A b p.1 * conj (A c p.2)) := by
  simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    change A b i * (X i j * conj (A c j)) = _
    ring

private theorem crossConjugate_avg {α ι κ : Type*} [Fintype α] [Fintype ι]
    (A : α → Matrix κ ι ℂ) (X : Matrix ι ι ℂ) (b c : κ) :
    uniformAverage (fun a => (A a * X * (A a)ᴴ) b c) =
      ∑ p : ι × ι, X p.1 p.2 * uniformAverage (fun a => A a b p.1 * conj (A a c p.2)) := by
  simp_rw [crossConjugate_apply, stepAverage_sum]
  exact Finset.sum_congr rfl fun _ _ => stepAverage_mul_left _ _

private theorem crossConjugate_factor {α ι ι' κ : Type*} [Fintype α] [Fintype ι] [Fintype ι']
    (A : α → Matrix κ ι ℂ) (B : α → Matrix κ ι' ℂ)
    (h : ∀ b c e f i j k l,
      uniformAverage (fun a =>
        (A a b i * conj (A a c j)) * (B a e k * conj (B a f l))) =
        uniformAverage (fun a => A a b i * conj (A a c j)) *
          uniformAverage (fun a => B a e k * conj (B a f l)))
    (X : Matrix ι ι ℂ) (Y : Matrix ι' ι' ℂ) (b c e f : κ) :
    uniformAverage (fun a => (A a * X * (A a)ᴴ) b c * conj ((B a * Y * (B a)ᴴ) e f)) =
      uniformAverage (fun a => (A a * X * (A a)ᴴ) b c) *
        conj (uniformAverage (fun a => (B a * Y * (B a)ᴴ) e f)) := by
  have hterm (a : α) :
      (A a * X * (A a)ᴴ) b c * conj ((B a * Y * (B a)ᴴ) e f) =
        ∑ p : ι × ι, ∑ q : ι' × ι', (X p.1 p.2 * conj (Y q.1 q.2)) *
          ((A a b p.1 * conj (A a c p.2)) * (B a f q.2 * conj (B a e q.1))) := by
    rw [crossConjugate_apply, crossConjugate_apply]
    simp only [map_sum, map_mul, starRingEnd_self_apply]
    rw [Fintype.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  simp only [hterm, stepAverage_sum, crossConjugate_avg, map_sum, map_mul]
  rw [Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [stepAverage_mul_left, h, ← crossAverage_conj]
  simp only [map_mul, starRingEnd_self_apply]
  have hcomm : uniformAverage (fun a => B a f q.2 * conj (B a e q.1)) =
      uniformAverage (fun a => conj (B a e q.1) * B a f q.2) :=
    congrArg uniformAverage (funext fun _ => mul_comm _ _)
  rw [hcomm]
  ring

section Contact

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ s r e : ℕ}

/-- The canonical vacuum contact with its output indices transported to the
fixed common end of two paths. -/
def vacuumContactMatrixAtEnd (t : Schedule F d R s₀) (u : t.Port) (z : Draw t)
    (k : ℕ) (he : s - k * t.freq u = e) : Matrix (Fin (D d R e)) (Fin (D d R s)) ℂ :=
  (vacuumContactMatrix t u z s k).submatrix (fun b => b.cast (congrArg (D d R) he.symm)) id

/-- An actual matrix-valued child on the declared output level. -/
def vacuumContactChildAtEnd (t : Schedule F d R s₀) (u : t.Port) (z : Draw t)
    (k : ℕ) (he : s - k * t.freq u = e) (X : Matrix (Fin (D d R s)) (Fin (D d R s)) ℂ) :
    Matrix (Fin (D d R e)) (Fin (D d R e)) ℂ :=
  let A := vacuumContactMatrixAtEnd t u z k he * mixer t u z s
  A * X * Aᴴ

theorem vacuumContactMatrixAtEnd_rfl (t : Schedule F d R s₀) (u : t.Port) (z : Draw t)
    (s k : ℕ) : vacuumContactMatrixAtEnd t u z k (rfl : s - k * t.freq u = _) =
      vacuumContactMatrix t u z s k := by
  rfl

private def crossOutputLabel (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port)
    (k : ℕ) (he : s - k * t.freq u = e) (b : Fin (D d R e)) : Fin (D d R s) :=
  ⟨b.val, b.isLt.trans_le (dimension_mono d hR (he ▸ Nat.sub_le s (k * t.freq u)))⟩

private theorem vacuumContactMatrixAtEnd_mul_apply (t : Schedule F d R s₀) (hR : 0 < R)
    (u : t.Port) (z : Draw t) (k : ℕ) (he : s - k * t.freq u = e)
    (U : Matrix (Fin (D d R s)) (Fin (D d R s)) ℂ) (b : Fin (D d R e)) (j : Fin (D d R s)) :
    (vacuumContactMatrixAtEnd t u z k he * U) b j =
      (Driven.phase t u z k * contact t u s b.val 0 k) * U (crossOutputLabel t hR u k he b) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (crossOutputLabel t hR u k he b)]
  · simp [vacuumContactMatrixAtEnd, vacuumContactMatrix, crossOutputLabel]
  · intro i _ hi
    have hne : b.val ≠ i.val := fun he => hi (Fin.ext he.symm)
    simp [vacuumContactMatrixAtEnd, vacuumContactMatrix, hne]
  · simp

private theorem endContact_mixer_correlation (t : Schedule F d R s₀) (hR : 0 < R)
    (u : t.Port) (z : Draw t) (k : ℕ) (he : s - k * t.freq u = e)
    (b c : Fin (D d R e)) (i j : Fin (D d R s)) :
    let A (a : Fin 3 → Fin 4 → Fin t.modulus) :=
      vacuumContactMatrixAtEnd t u (Function.update z u (a, (z u).2)) k he *
        mixer t u (Function.update z u (a, (z u).2)) s
    let C (b : Fin (D d R e)) := Driven.phase t u z k * contact t u s b.val 0 k
    uniformAverage (fun a => A a b i * conj (A a c j)) =
      (C b * conj (C c)) * uniformEntryCorrelation
        (fun a : Fin 3 → Fin 4 → Fin t.modulus => mixer t u (Function.update z u (a, (z u).2)) s)
        (crossOutputLabel t hR u k he b) (crossOutputLabel t hR u k he c) i j := by
  dsimp only
  let C (b : Fin (D d R e)) := Driven.phase t u z k * contact t u s b.val 0 k
  let U (a : Fin 3 → Fin 4 → Fin t.modulus) := mixer t u (Function.update z u (a, (z u).2)) s
  let idx := crossOutputLabel t hR u k he
  have hterm (a : Fin 3 → Fin 4 → Fin t.modulus) :
      ((vacuumContactMatrixAtEnd t u (Function.update z u (a, (z u).2)) k he * U a) b i) *
          conj ((vacuumContactMatrixAtEnd t u (Function.update z u (a, (z u).2)) k he * U a) c j) =
        (C b * conj (C c)) * (U a (idx b) i * conj (U a (idx c) j)) := by
    rw [vacuumContactMatrixAtEnd_mul_apply t hR, vacuumContactMatrixAtEnd_mul_apply t hR]
    simp only [C, idx, Driven.phase, Function.update_self, map_mul]
    ring
  simp only [hterm, stepAverage_mul_left, uniformEntryCorrelation, C, U, idx]

private theorem endContact_mixer_cross_correlation (t : Schedule F d R s₀) (hR : 0 < R)
    (u : t.Port) (z : Draw t) (hs : s ≤ s₀) (hr : r ≤ s₀) (hne : s ≠ r)
    (k l : ℕ) (he : s - k * t.freq u = e) (he' : r - l * t.freq u = e)
    (b c f g : Fin (D d R e)) (i j : Fin (D d R s)) (p q : Fin (D d R r)) :
    let A (a : Fin 3 → Fin 4 → Fin t.modulus) :=
      vacuumContactMatrixAtEnd t u (Function.update z u (a, (z u).2)) k he *
        mixer t u (Function.update z u (a, (z u).2)) s
    let B (a : Fin 3 → Fin 4 → Fin t.modulus) :=
      vacuumContactMatrixAtEnd t u (Function.update z u (a, (z u).2)) l he' *
        mixer t u (Function.update z u (a, (z u).2)) r
    uniformAverage (fun a => (A a b i * conj (A a c j)) * (B a f p * conj (B a g q))) =
      uniformAverage (fun a => A a b i * conj (A a c j)) *
        uniformAverage (fun a => B a f p * conj (B a g q)) := by
  let U (a : Fin 3 → Fin 4 → Fin t.modulus) := mixer t u (Function.update z u (a, (z u).2)) s
  let V (a : Fin 3 → Fin 4 → Fin t.modulus) := mixer t u (Function.update z u (a, (z u).2)) r
  let A (a : Fin 3 → Fin 4 → Fin t.modulus) :=
    vacuumContactMatrixAtEnd t u (Function.update z u (a, (z u).2)) k he * U a
  let B (a : Fin 3 → Fin 4 → Fin t.modulus) :=
    vacuumContactMatrixAtEnd t u (Function.update z u (a, (z u).2)) l he' * V a
  let C (b : Fin (D d R e)) := Driven.phase t u z k * contact t u s b.val 0 k
  let E (b : Fin (D d R e)) := Driven.phase t u z l * contact t u r b.val 0 l
  let idx := crossOutputLabel t hR u k he
  let idx' := crossOutputLabel t hR u l he'
  have hterm (a : Fin 3 → Fin 4 → Fin t.modulus) :
      (A a b i * conj (A a c j)) * (B a f p * conj (B a g q)) =
        ((C b * conj (C c)) * (E f * conj (E g))) *
          ((U a (idx b) i * conj (U a (idx c) j)) * (V a (idx' f) p * conj (V a (idx' g) q))) := by
    simp only [A, B, vacuumContactMatrixAtEnd_mul_apply t hR, Driven.phase, Function.update_self,
      C, E, idx, idx', map_mul]
    ring
  change uniformAverage (fun a => (A a b i * conj (A a c j)) * (B a f p * conj (B a g q))) = _
  simp only [hterm, stepAverage_mul_left]
  rw [show uniformAverage (fun a =>
    (U a (idx b) i * conj (U a (idx c) j)) * (V a (idx' f) p * conj (V a (idx' g) q))) = _ from
      mixer_cross_entryCorrelation_at_port t hR u z hs hr hne (idx b) (idx c) i j (idx' f) (idx' g) p q]
  rw [endContact_mixer_correlation t hR, endContact_mixer_correlation t hR]
  change ((C b * conj (C c)) * (E f * conj (E g))) *
      (uniformEntryCorrelation U (idx b) (idx c) i j * uniformEntryCorrelation V (idx' f) (idx' g) p q) =
    ((C b * conj (C c)) * uniformEntryCorrelation U (idx b) (idx c) i j) *
      ((E f * conj (E g)) * uniformEntryCorrelation V (idx' f) (idx' g) p q)
  ring

private theorem crossTrace_pair_apply {κ : Type*} [Fintype κ] (A B : Matrix κ κ ℂ) :
    Matrix.trace (A * Bᴴ) = ∑ b, ∑ c, A b c * conj (B b c) := rfl

/-- At a common end, two children from distinct parent energies have the
expected Hilbert–Schmidt product of their separate conditional means. -/
theorem vacuumContact_cross_trace_factor_at_port (t : Schedule F d R s₀) (hR : 0 < R)
    (u : t.Port) (z : Draw t) (hs : s ≤ s₀) (hr : r ≤ s₀) (hne : s ≠ r)
    (k l : ℕ) (he : s - k * t.freq u = e) (he' : r - l * t.freq u = e)
    (X : Matrix (Fin (D d R s)) (Fin (D d R s)) ℂ)
    (Y : Matrix (Fin (D d R r)) (Fin (D d R r)) ℂ) :
    let C (a : Fin 3 → Fin 4 → Fin t.modulus) :=
      vacuumContactChildAtEnd t u (Function.update z u (a, (z u).2)) k he X
    let E (a : Fin 3 → Fin 4 → Fin t.modulus) :=
      vacuumContactChildAtEnd t u (Function.update z u (a, (z u).2)) l he' Y
    uniformAverage (fun a => Matrix.trace (C a * (E a)ᴴ)) =
      Matrix.trace (uniformMatrixAverage C * (uniformMatrixAverage E)ᴴ) := by
  let A (a : Fin 3 → Fin 4 → Fin t.modulus) :=
    vacuumContactMatrixAtEnd t u (Function.update z u (a, (z u).2)) k he *
      mixer t u (Function.update z u (a, (z u).2)) s
  let B (a : Fin 3 → Fin 4 → Fin t.modulus) :=
    vacuumContactMatrixAtEnd t u (Function.update z u (a, (z u).2)) l he' *
      mixer t u (Function.update z u (a, (z u).2)) r
  change uniformAverage (fun a => Matrix.trace ((A a * X * (A a)ᴴ) * (B a * Y * (B a)ᴴ)ᴴ)) =
    Matrix.trace (uniformMatrixAverage (fun a => A a * X * (A a)ᴴ) *
      (uniformMatrixAverage (fun a => B a * Y * (B a)ᴴ))ᴴ)
  simp only [crossTrace_pair_apply, stepAverage_sum, uniformMatrixAverage, Matrix.of_apply]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    crossConjugate_factor A B
      (endContact_mixer_cross_correlation t hR u z hs hr hne k l he he') X Y b c b c

private theorem crossPhase_norm (t : Schedule F d R s₀) (u : t.Port) (z : Draw t) (k : ℕ) :
    ‖Driven.phase t u z k‖ = 1 := by
  have h (x : ℝ) : ‖cis x‖ = 1 := by simp [cis, Complex.norm_exp, Complex.mul_re]
  exact h _

/-- The mean of an actual vacuum-contact child is diagonal on the common end.
Each diagonal entry is its vacuum transmission probability times the normalized
incoming trace. -/
theorem vacuumContactChild_mean_entry_at_port (t : Schedule F d R s₀) (hR : 0 < R)
    (u : t.Port) (z : Draw t) (hs : s ≤ s₀) (k : ℕ) (he : s - k * t.freq u = e)
    (X : Matrix (Fin (D d R s)) (Fin (D d R s)) ℂ) (b c : Fin (D d R e)) :
    uniformMatrixAverage (fun a : Fin 3 → Fin 4 → Fin t.modulus =>
      vacuumContactChildAtEnd t u (Function.update z u (a, (z u).2)) k he X) b c =
      if b = c then (‖contact t u s b.val 0 k‖ ^ 2 : ℝ) * (Matrix.trace X / (D d R s : ℂ)) else 0 := by
  let A (a : Fin 3 → Fin 4 → Fin t.modulus) :=
    vacuumContactMatrixAtEnd t u (Function.update z u (a, (z u).2)) k he *
      mixer t u (Function.update z u (a, (z u).2)) s
  let idx := crossOutputLabel t hR u k he
  let C (b : Fin (D d R e)) := Driven.phase t u z k * contact t u s b.val 0 k
  have hidx : idx b = idx c ↔ b = c :=
    ⟨fun h => Fin.ext (show b.val = c.val from congrArg (fun i : Fin (D d R s) => i.val) h), congrArg idx⟩
  have hnorm : C b * conj (C b) = (‖contact t u s b.val 0 k‖ ^ 2 : ℝ) := by
    rw [Complex.mul_conj']
    simp only [C, norm_mul, crossPhase_norm, one_mul, Complex.ofReal_pow]
  have hcopy (i j : Fin (D d R s)) :
      uniformAverage (fun a => A a b i * conj (A a c j)) =
        (C b * conj (C c)) * (if b = c ∧ i = j then (D d R s : ℂ)⁻¹ else 0) := by
    change uniformAverage (fun a : Fin 3 → Fin 4 → Fin t.modulus =>
      (vacuumContactMatrixAtEnd t u (Function.update z u (a, (z u).2)) k he *
        mixer t u (Function.update z u (a, (z u).2)) s) b i *
      conj ((vacuumContactMatrixAtEnd t u (Function.update z u (a, (z u).2)) k he *
        mixer t u (Function.update z u (a, (z u).2)) s) c j)) = _
    rw [endContact_mixer_correlation t hR, mixer_entryCorrelation_at_port_all_levels t hR u z hs]
    change (C b * conj (C c)) * (if idx b = idx c ∧ i = j then (D d R s : ℂ)⁻¹ else 0) = _
    simp only [hidx]
  change uniformAverage (fun a => (A a * X * (A a)ᴴ) b c) = _
  rw [crossConjugate_avg]
  simp only [hcopy]
  by_cases heq : b = c
  · subst c
    simp only [eq_self, true_and, ite_true, hnorm, mul_ite, mul_zero, Fintype.sum_prod_type,
      Finset.sum_ite_eq, Finset.mem_univ]
    rw [← Finset.sum_mul]
    change Matrix.trace X * ((‖contact t u s b.val 0 k‖ ^ 2 : ℝ) * (D d R s : ℂ)⁻¹) = _
    rw [div_eq_mul_inv, mul_left_comm]
  · simp [heq]

/-- The exact cross term for the actual contacts, in terms of the two incoming
traces and the overlap of their vacuum transmission weights. -/
theorem vacuumContact_cross_trace_at_port (t : Schedule F d R s₀) (hR : 0 < R)
    (u : t.Port) (z : Draw t) (hs : s ≤ s₀) (hr : r ≤ s₀) (hne : s ≠ r)
    (k l : ℕ) (he : s - k * t.freq u = e) (he' : r - l * t.freq u = e)
    (X : Matrix (Fin (D d R s)) (Fin (D d R s)) ℂ)
    (Y : Matrix (Fin (D d R r)) (Fin (D d R r)) ℂ) :
    let C (a : Fin 3 → Fin 4 → Fin t.modulus) :=
      vacuumContactChildAtEnd t u (Function.update z u (a, (z u).2)) k he X
    let E (a : Fin 3 → Fin 4 → Fin t.modulus) :=
      vacuumContactChildAtEnd t u (Function.update z u (a, (z u).2)) l he' Y
    uniformAverage (fun a => Matrix.trace (C a * (E a)ᴴ)) =
      (Matrix.trace X / (D d R s : ℂ)) * conj (Matrix.trace Y / (D d R r : ℂ)) *
        ((∑ b : Fin (D d R e), ‖contact t u s b.val 0 k‖ ^ 2 * ‖contact t u r b.val 0 l‖ ^ 2 : ℝ) : ℂ) := by
  dsimp only
  rw [vacuumContact_cross_trace_factor_at_port t hR u z hs hr hne k l he he' X Y]
  rw [crossTrace_pair_apply]
  let c := Matrix.trace X / (D d R s : ℂ)
  let f := Matrix.trace Y / (D d R r : ℂ)
  have hterm (i j : Fin (D d R e)) :
      uniformMatrixAverage (fun a : Fin 3 → Fin 4 → Fin t.modulus =>
        vacuumContactChildAtEnd t u (Function.update z u (a, (z u).2)) k he X) i j *
        conj (uniformMatrixAverage (fun a : Fin 3 → Fin 4 → Fin t.modulus =>
          vacuumContactChildAtEnd t u (Function.update z u (a, (z u).2)) l he' Y) i j) =
      if i = j then c * conj f * ((‖contact t u s i.val 0 k‖ ^ 2 *
        ‖contact t u r i.val 0 l‖ ^ 2 : ℝ) : ℂ) else 0 := by
    rw [vacuumContactChild_mean_entry_at_port t hR u z hs,
      vacuumContactChild_mean_entry_at_port t hR u z hr]
    by_cases hij : i = j
    · simp only [hij, ite_true, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, c, f]
      ring
    · simp [hij]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Complex.ofReal_sum, Finset.mul_sum, c, f]

/-- Passivity bounds the absolute conditional cross trace by the product of
the absolute incoming traces divided by the first incoming dimension. -/
theorem vacuumContact_cross_trace_norm_le_at_port (t : Schedule F d R s₀) (hR : 0 < R)
    (u : t.Port) (z : Draw t) (hs : s ≤ s₀) (hr : r ≤ s₀) (hne : s ≠ r)
    (k l : ℕ) (he : s - k * t.freq u = e) (he' : r - l * t.freq u = e)
    (X : Matrix (Fin (D d R s)) (Fin (D d R s)) ℂ)
    (Y : Matrix (Fin (D d R r)) (Fin (D d R r)) ℂ) :
    let C (a : Fin 3 → Fin 4 → Fin t.modulus) :=
      vacuumContactChildAtEnd t u (Function.update z u (a, (z u).2)) k he X
    let E (a : Fin 3 → Fin 4 → Fin t.modulus) :=
      vacuumContactChildAtEnd t u (Function.update z u (a, (z u).2)) l he' Y
    ‖uniformAverage (fun a => Matrix.trace (C a * (E a)ᴴ))‖ ≤
      ‖Matrix.trace X‖ * ‖Matrix.trace Y‖ / (D d R s : ℝ) := by
  dsimp only
  rw [vacuumContact_cross_trace_at_port t hR u z hs hr hne k l he he' X Y]
  let w (b : Fin (D d R e)) := ‖contact t u s b.val 0 k‖ ^ 2 * ‖contact t u r b.val 0 l‖ ^ 2
  have hw₀ : 0 ≤ ∑ b, w b := Finset.sum_nonneg fun b _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hw₁ : (∑ b, w b) ≤ (D d R r : ℝ) := by
    have he_le : e ≤ r := he' ▸ Nat.sub_le r (l * t.freq u)
    calc
      _ ≤ ∑ _b : Fin (D d R e), (1 : ℝ) := by
        refine Finset.sum_le_sum fun b _ => ?_
        have hb := vacuumContactWeight_mem_Icc t u hR hs k (crossOutputLabel t hR u k he b)
        have hb' := vacuumContactWeight_mem_Icc t u hR hr l (crossOutputLabel t hR u l he' b)
        exact (mul_le_mul_of_nonneg_right hb.2 hb'.1).trans (by simpa only [one_mul] using hb'.2)
      _ = (D d R e : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ ≤ _ := by exact_mod_cast dimension_mono d hR he_le
  have hrpos : (D d R r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dim_pos d R r).ne'
  change ‖(Matrix.trace X / (D d R s : ℂ)) * conj (Matrix.trace Y / (D d R r : ℂ)) *
    ((∑ b, w b : ℝ) : ℂ)‖ ≤ _
  simp only [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hw₀]
  calc
    _ ≤ (‖Matrix.trace X‖ / (D d R s : ℝ)) * (‖Matrix.trace Y‖ / (D d R r : ℝ)) * D d R r :=
      mul_le_mul_of_nonneg_left hw₁ (by positivity)
    _ = _ := by rw [mul_assoc, div_mul_cancel₀ _ hrpos, div_mul_eq_mul_div]

end Contact

end QG.Scalar.Records
