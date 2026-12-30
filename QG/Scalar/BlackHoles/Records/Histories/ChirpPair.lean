import QG.Scalar.BlackHoles.Records.Histories.MixerMoment

/-! The two-copy diagonal average for a single driven Fourier/chirp layer. -/

noncomputable section
open scoped Classical ComplexConjugate

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven

private theorem cis_add_pair (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem cis_mul_conj_cis_pair (a b : ℝ) : cis a * conj (cis b) = cis (a - b) := by
  rw [cis, cis, cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add]
  push_cast
  congr 1
  ring

private def linearDiff {n : ℕ} (j₁ j₂ k₁ k₂ : Fin n) : ℤ :=
  ((j₁.val : ℤ) + 1) + ((j₂.val : ℤ) + 1) - (((k₁.val : ℤ) + 1) + ((k₂.val : ℤ) + 1))

private def squareDiff {n : ℕ} (j₁ j₂ k₁ k₂ : Fin n) : ℤ :=
  ((j₁.val : ℤ) + 1) ^ 2 + ((j₂.val : ℤ) + 1) ^ 2 -
    (((k₁.val : ℤ) + 1) ^ 2 + ((k₂.val : ℤ) + 1) ^ 2)

private theorem pair_eq_of_power_sums {a b c d : ℤ} (hsum : a + b = c + d)
    (hsquares : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hproduct : a * b = c * d := by
    have hsum_sq := congrArg (fun t : ℤ => t ^ 2) hsum
    nlinarith only [hsum_sq, hsquares]
  have hroot : (a - c) * (a - d) = 0 := by
    calc
      _ = a ^ 2 - a * (c + d) + c * d := by ring
      _ = 0 := by rw [← hsum, ← hproduct]; ring
  rcases mul_eq_zero.mp hroot with hc | hd
  · left
    omega
  · right
    omega

private theorem linearDiff_abs_lt {n : ℕ} (j₁ j₂ k₁ k₂ : Fin n) :
    |linearDiff j₁ j₂ k₁ k₂| < (n : ℤ) ^ 2 := by
  have hlow : -(2 * (n : ℤ) - 2) ≤ linearDiff j₁ j₂ k₁ k₂ := by
    unfold linearDiff
    omega
  have hhigh : linearDiff j₁ j₂ k₁ k₂ ≤ 2 * (n : ℤ) - 2 := by
    unfold linearDiff
    omega
  exact abs_lt.mpr ⟨by nlinarith only [hlow, sq_nonneg ((n : ℤ) - 1)],
    by nlinarith only [hhigh, sq_nonneg ((n : ℤ) - 1)]⟩

private theorem squareDiff_abs_lt {n : ℕ} (j₁ j₂ k₁ k₂ : Fin n)
    (hlinear : linearDiff j₁ j₂ k₁ k₂ = 0) :
    |squareDiff j₁ j₂ k₁ k₂| < (n : ℤ) ^ 2 := by
  have hsplit : 2 * squareDiff j₁ j₂ k₁ k₂ =
      ((j₁.val : ℤ) - j₂.val) ^ 2 - ((k₁.val : ℤ) - k₂.val) ^ 2 := by
    have hsum_sq := congrArg (fun t : ℤ => t ^ 2) (sub_eq_zero.mp hlinear)
    unfold squareDiff
    nlinarith only [hsum_sq]
  have hj : ((j₁.val : ℤ) - j₂.val) ^ 2 ≤ (n : ℤ) ^ 2 := sq_le_sq' (by omega) (by omega)
  have hk : ((k₁.val : ℤ) - k₂.val) ^ 2 ≤ (n : ℤ) ^ 2 := sq_le_sq' (by omega) (by omega)
  have hn : 0 < (n : ℤ) ^ 2 := by
    have hn' : 0 < (n : ℤ) := by exact_mod_cast Nat.zero_lt_of_lt j₁.isLt
    positivity
  exact abs_lt.mpr ⟨by nlinarith only [hsplit, hk, hn, sq_nonneg ((j₁.val : ℤ) - j₂.val)],
    by nlinarith only [hsplit, hj, hn, sq_nonneg ((k₁.val : ℤ) - k₂.val)]⟩

private def chirpCharacter {m : ℕ} (c : Fin 4 → ℤ) (a : Fin 4 → Fin m) : ℂ :=
  cis (2 * Real.pi * (∑ j, (c j : ℝ) * ((a j).val : ℝ)) / m)

private theorem average_chirpCharacter_eq_zero {m : ℕ} (hm : 0 < m) (c : Fin 4 → ℤ)
    (i : Fin 4) (h : ¬ (m : ℤ) ∣ c i) :
    uniformAverage (chirpCharacter (m := m) c) = 0 := by
  let e := Fin.insertNthEquiv (fun _ : Fin 4 => Fin m) i
  unfold uniformAverage
  rw [← Equiv.sum_comp e (chirpCharacter (m := m) c), Fintype.sum_prod_type, Finset.sum_comm]
  let offset (b : Fin 3 → Fin m) : ℝ :=
    2 * Real.pi * ((∑ j, (c (i.succAbove j) : ℝ) * ((b j).val : ℝ)) - (c i : ℝ)) / m
  have hterm (k : Fin m) (b : Fin 3 → Fin m) :
      chirpCharacter c (e (k, b)) =
        cis (offset b) * cis (2 * Real.pi * (c i : ℝ) * ((k.val : ℝ) + 1) / m) := by
    rw [chirpCharacter, Fin.sum_univ_succAbove _ i, ← cis_add_pair]
    simp only [e, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
    congr 1
    dsimp only [offset]
    ring
  simp only [hterm, ← Finset.mul_sum, sum_fourier_character hm, ite_eq_right h,
    mul_zero, Finset.sum_const_zero]

private theorem chirp_pair_eq_character {n m : ℕ} (s : ℕ) (a : Fin 4 → Fin m)
    (j₁ j₂ k₁ k₂ : Fin n) :
    chirp s a (j₁.val + 1) * chirp s a (j₂.val + 1) *
        conj (chirp s a (k₁.val + 1) * chirp s a (k₂.val + 1)) =
      chirpCharacter ![linearDiff j₁ j₂ k₁ k₂, (s : ℤ) * linearDiff j₁ j₂ k₁ k₂,
        squareDiff j₁ j₂ k₁ k₂, (s : ℤ) * squareDiff j₁ j₂ k₁ k₂] a := by
  simp only [chirp, ← cis_add_pair, cis_mul_conj_cis_pair, chirpCharacter]
  congr 1
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    linearDiff, squareDiff]
  push_cast
  ring

/-- Two chirps and two conjugate chirps average to the unordered-pair
indicator over the uniform coefficient tuple, at every level `s`. -/
theorem chirp_pair_average {n m : ℕ} (hnm : n ^ 2 ≤ m) (s : ℕ) (j₁ j₂ k₁ k₂ : Fin n) :
    uniformAverage (fun a : Fin 4 → Fin m =>
      chirp s a (j₁.val + 1) * chirp s a (j₂.val + 1) *
        conj (chirp s a (k₁.val + 1) * chirp s a (k₂.val + 1))) =
      if (j₁ = k₁ ∧ j₂ = k₂) ∨ (j₁ = k₂ ∧ j₂ = k₁) then 1 else 0 := by
  let u := linearDiff j₁ j₂ k₁ k₂
  let v := squareDiff j₁ j₂ k₁ k₂
  let c : Fin 4 → ℤ := ![u, (s : ℤ) * u, v, (s : ℤ) * v]
  have hsum : uniformAverage (fun a : Fin 4 → Fin m =>
      chirp s a (j₁.val + 1) * chirp s a (j₂.val + 1) *
        conj (chirp s a (k₁.val + 1) * chirp s a (k₂.val + 1))) =
      uniformAverage (chirpCharacter (m := m) c) := by
    congr 1
    funext a
    exact chirp_pair_eq_character s a j₁ j₂ k₁ k₂
  rw [hsum]
  have hm : 0 < m := (pow_pos (Nat.zero_lt_of_lt j₁.isLt) _).trans_le hnm
  have hnmZ : (n : ℤ) ^ 2 ≤ (m : ℤ) := by exact_mod_cast hnm
  split_ifs with hp
  · have hu : u = 0 := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [u, linearDiff, add_comm]
    have hv : v = 0 := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [v, squareDiff, add_comm]
    have hconst (a : Fin 4 → Fin m) : chirpCharacter c a = 1 := by
      simp [chirpCharacter, c, hu, hv, Fin.sum_univ_four, cis]
    have : Nonempty (Fin 4 → Fin m) := ⟨fun _ => ⟨0, hm⟩⟩
    have hcard : (Fintype.card (Fin 4 → Fin m) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [uniformAverage, hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, inv_mul_cancel₀ hcard]
  · by_cases hu : u = 0
    · have hv : v ≠ 0 := by
        intro hv
        apply hp
        rcases pair_eq_of_power_sums (sub_eq_zero.mp hu) (sub_eq_zero.mp hv) with h₁ | h₂
        · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      apply average_chirpCharacter_eq_zero hm c 2
      exact fun hd => hv (Int.eq_zero_of_abs_lt_dvd hd
        ((squareDiff_abs_lt j₁ j₂ k₁ k₂ hu).trans_le hnmZ))
    · apply average_chirpCharacter_eq_zero hm c 0
      exact fun hd => hu (Int.eq_zero_of_abs_lt_dvd hd
        ((linearDiff_abs_lt j₁ j₂ k₁ k₂).trans_le hnmZ))

/-- The fourth entry moment of a uniformly sampled matrix family. -/
def uniformTwoCopyEntryCorrelation {α ι : Type*} [Fintype α] (X : α → Matrix ι ι ℂ)
    (i₁ i₂ i₁' i₂' j₁ j₂ j₁' j₂' : ι) : ℂ :=
  uniformAverage fun a => X a i₁ j₁ * X a i₂ j₂ * conj (X a i₁' j₁' * X a i₂' j₂')

/-- The single-layer fourth entry moment is the Fourier factor on equal
unordered pairs of columns, with every other pair projected out. -/
theorem fourierChirpLayer_twoCopyEntryCorrelation {n m s : ℕ} (hnm : n ^ 2 ≤ m)
    (i₁ i₂ i₁' i₂' j₁ j₂ j₁' j₂' : Fin n) :
    uniformTwoCopyEntryCorrelation (fourierChirpLayer n s (m := m))
        i₁ i₂ i₁' i₂' j₁ j₂ j₁' j₂' =
      if (j₁ = j₁' ∧ j₂ = j₂') ∨ (j₁ = j₂' ∧ j₂ = j₁') then
        fourier n i₁ j₁ * fourier n i₂ j₂ * conj (fourier n i₁' j₁' * fourier n i₂' j₂')
      else 0 := by
  let C := fourier n i₁ j₁ * fourier n i₂ j₂ * conj (fourier n i₁' j₁' * fourier n i₂' j₂')
  let f (a : Fin 4 → Fin m) := chirp s a (j₁.val + 1) * chirp s a (j₂.val + 1) *
    conj (chirp s a (j₁'.val + 1) * chirp s a (j₂'.val + 1))
  have hfactor (a : Fin 4 → Fin m) :
      fourierChirpLayer n s a i₁ j₁ * fourierChirpLayer n s a i₂ j₂ *
        conj (fourierChirpLayer n s a i₁' j₁' * fourierChirpLayer n s a i₂' j₂') = C * f a := by
    simp only [fourierChirpLayer, Matrix.mul_diagonal, Matrix.of_apply, C, f, map_mul]
    ring
  simp only [uniformTwoCopyEntryCorrelation, hfactor]
  have haverage : uniformAverage (fun a => C * f a) = C * uniformAverage f := by
    rw [uniformAverage, uniformAverage, ← Finset.mul_sum]
    ring
  rw [haverage, show uniformAverage f = _ from chirp_pair_average hnm s j₁ j₂ j₁' j₂']
  split <;> simp [C]

/-- The canonical schedule modulus accommodates the second moment at every
level up to its rounded starting count. -/
theorem schedule_dimension_sq_le_modulus {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
    (t : Schedule F d R s₀) (hR : 0 < R) {s : ℕ} (hs : s ≤ s₀) :
    D d R s ^ 2 ≤ t.modulus := by
  obtain ⟨_, _, hmod, _⟩ := t.layers
  calc
    _ ≤ D d R s₀ ^ 2 := Nat.pow_le_pow_left (dimension_mono d hR hs) 2
    _ ≤ 32 * (1 + s₀) * D d R s₀ ^ 2 := by
      simpa only [one_mul] using
        Nat.mul_le_mul_right (D d R s₀ ^ 2) (show 1 ≤ 32 * (1 + s₀) by omega)
    _ ≤ _ := hmod.le

end QG.Scalar.Records
