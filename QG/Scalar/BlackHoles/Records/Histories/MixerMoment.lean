import QG.Scalar.BlackHoles.Records.Histories.Mixer
import QG.Scalar.BlackHoles.Records.Histories.ContactLaw

/-! Uniform entry correlations for the driven Fourier/chirp mixer. -/

noncomputable section
open scoped Classical ComplexConjugate

namespace QG.Scalar.Records
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven

/-- The uniform complex average on a finite type. -/
def uniformAverage {α : Type*} [Fintype α] (f : α → ℂ) : ℂ :=
  (Fintype.card α : ℂ)⁻¹ * ∑ a, f a

/-- One layer of the driven mixer, with Fourier size `n` and chirp modulus `m`. -/
def fourierChirpLayer (n s : ℕ) {m : ℕ} (a : Fin 4 → Fin m) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fourier n) * Matrix.diagonal (fun j : Fin n => chirp s a (j.val + 1))

/-- The entry correlation of a matrix-valued family under uniform sampling. -/
def uniformEntryCorrelation {α ι : Type*} [Fintype α] (X : α → Matrix ι ι ℂ)
    (i i' j j' : ι) : ℂ :=
  uniformAverage fun a => X a i j * conj (X a i' j')

private theorem average_congr_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℂ) :
    uniformAverage (fun a => f (e a)) = uniformAverage f := by
  unfold uniformAverage
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

private theorem cis_mul_conj_cis_moment (a b : ℝ) :
    cis a * conj (cis b) = cis (a - b) := by
  rw [cis, cis, cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem cis_add_moment (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem chirp_head_sum_zero {n m : ℕ} (hnm : n ≤ m) (s : ℕ)
    (b : Fin 3 → Fin m) (j j' : Fin n) (h : j ≠ j') :
    (∑ k : Fin m, chirp s (Fin.cons k b) (j.val + 1) *
      conj (chirp s (Fin.cons k b) (j'.val + 1))) = 0 := by
  let ω : ℤ := (j.val : ℤ) - (j'.val : ℤ)
  let r : ℝ := (j.val : ℝ) + 1
  let r' : ℝ := (j'.val : ℝ) + 1
  let c : ℝ := 2 * Real.pi *
    ((s : ℝ) * (b 0).val * (r - r') +
      ((b 1).val + (s : ℝ) * (b 2).val) * (r ^ 2 - r' ^ 2) - (ω : ℝ)) / m
  have hdvd : ¬ (m : ℤ) ∣ ω := by
    intro hd
    have hj : (j.val : ℤ) < (m : ℤ) := by exact_mod_cast j.isLt.trans_le hnm
    have hj' : (j'.val : ℤ) < (m : ℤ) := by exact_mod_cast j'.isLt.trans_le hnm
    have habs : |ω| < (m : ℤ) := by
      dsimp [ω]
      exact abs_lt.mpr ⟨by omega, by omega⟩
    apply h
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd habs))
  have hterm (k : Fin m) :
      chirp s (Fin.cons k b) (j.val + 1) * conj (chirp s (Fin.cons k b) (j'.val + 1)) =
        cis c * cis (2 * Real.pi * (ω : ℝ) * ((k.val : ℝ) + 1) / m) := by
    simp only [chirp, Fin.cons_zero, Fin.cons_succ, show (1 : Fin 4) = Fin.succ 0 from rfl,
      show (2 : Fin 4) = Fin.succ 1 from rfl, show (3 : Fin 4) = Fin.succ 2 from rfl]
    rw [cis_mul_conj_cis_moment, ← cis_add_moment]
    congr 1
    dsimp only [c, r, r', ω]
    push_cast
    ring
  simp only [hterm, ← Finset.mul_sum]
  rw [sum_fourier_character (j.isLt.trans_le hnm |> Nat.zero_lt_of_lt), ite_eq_right hdvd, mul_zero]

private theorem layer_apply {n m s : ℕ} (a : Fin 4 → Fin m) (i j : Fin n) :
    fourierChirpLayer n s a i j = fourier n i j * chirp s a (j.val + 1) := by
  simp only [fourierChirpLayer, Matrix.mul_diagonal, Matrix.of_apply]

/-- Uniform chirps kill off-diagonal column correlations in a single layer. -/
theorem fourierChirpLayer_entryCorrelation {n m s : ℕ} (hnm : n ≤ m)
    (i i' j j' : Fin n) :
    uniformEntryCorrelation (fourierChirpLayer n s (m := m)) i i' j j' =
      if j = j' then fourier n i j * conj (fourier n i' j) else 0 := by
  classical
  let f := fun a : Fin 4 → Fin m => fourierChirpLayer n s a i j *
    conj (fourierChirpLayer n s a i' j')
  change uniformAverage f = _
  have hfactor (a : Fin 4 → Fin m) :
      f a = (fourier n i j * conj (fourier n i' j')) *
        (chirp s a (j.val + 1) * conj (chirp s a (j'.val + 1))) := by
    simp only [f, layer_apply, map_mul]
    ring
  by_cases he : j = j'
  · subst j'
    rw [ite_eq_left rfl]
    have hf (a : Fin 4 → Fin m) : f a = fourier n i j * conj (fourier n i' j) := by
      rw [hfactor]
      unfold chirp
      rw [cis_mul_conj_cis_moment, sub_self]
      simp [cis]
    have hm : 0 < m := Nat.zero_lt_of_lt (j.isLt.trans_le hnm)
    have : Nonempty (Fin 4 → Fin m) := ⟨fun _ => ⟨0, hm⟩⟩
    have hc : (Fintype.card (Fin 4 → Fin m) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [uniformAverage, hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · rw [ite_eq_right he, ← average_congr_equiv (Fin.consEquiv (fun _ : Fin 4 => Fin m)) f]
    unfold uniformAverage
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [hfactor, ← Finset.mul_sum]
    have hs (b : Fin 3 → Fin m) :
        (∑ k : Fin m, chirp s ((Fin.consEquiv (fun _ : Fin 4 => Fin m)) (k, b)) (j.val + 1) *
          conj (chirp s ((Fin.consEquiv (fun _ : Fin 4 => Fin m)) (k, b)) (j'.val + 1))) = 0 :=
      chirp_head_sum_zero hnm s b j j' he
    simp only [hs, Finset.sum_const_zero, mul_zero]

private theorem average_sum {α ι : Type*} [Fintype α] [Fintype ι] (f : α → ι → ℂ) :
    uniformAverage (fun a => ∑ i, f a i) = ∑ i, uniformAverage (fun a => f a i) := by
  unfold uniformAverage
  rw [Finset.sum_comm, Finset.mul_sum]

private theorem average_prod_mul {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℂ) (g : β → ℂ) :
    uniformAverage (fun ab : β × α => f ab.2 * g ab.1) =
      uniformAverage f * uniformAverage g := by
  simp only [uniformAverage, Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
    ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private theorem entryCorrelation_equiv {α β ι : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (X : β → Matrix ι ι ℂ) (i i' j j' : ι) :
    uniformEntryCorrelation (fun a => X (e a)) i i' j j' =
      uniformEntryCorrelation X i i' j j' :=
  average_congr_equiv e fun b => X b i j * conj (X b i' j')

private theorem entryCorrelation_comp {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (X : α → Matrix ι ι ℂ) (Y : β → Matrix ι ι ℂ) (i i' j j' : ι) :
    uniformEntryCorrelation (fun ab : β × α => X ab.2 * Y ab.1) i i' j j' =
      ∑ k, ∑ l, uniformEntryCorrelation X i i' k l * uniformEntryCorrelation Y k l j j' := by
  have h (ab : β × α) :
      (X ab.2 * Y ab.1) i j * conj ((X ab.2 * Y ab.1) i' j') =
        ∑ k, ∑ l, (X ab.2 i k * conj (X ab.2 i' l)) *
          (Y ab.1 k j * conj (Y ab.1 l j')) := by
    simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp only [uniformEntryCorrelation, h, average_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  exact average_prod_mul (fun a => X a i k * conj (X a i' l))
    (fun b => Y b k j * conj (Y b l j'))

private theorem fourier_entry_norm {n : ℕ} (i j : Fin n) :
    fourier n i j * conj (fourier n i j) = (n : ℂ)⁻¹ := by
  unfold Driven.fourier
  rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, cis_mul_conj_cis_moment, sub_self,
    ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  simp [cis]

private theorem fourier_rows {n : ℕ} (i i' : Fin n) :
    (∑ j, fourier n i j * conj (fourier n i' j)) = if i = i' then 1 else 0 := by
  have h := Matrix.mem_unitaryGroup_iff.mp (fourier_unitary n)
  simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, Matrix.of_apply, Complex.star_def] using
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i') h

private def twoFourierChirpLayers (n s : ℕ) {m : ℕ} (a : Fin 2 → Fin 4 → Fin m) :
    Matrix (Fin n) (Fin n) ℂ :=
  fourierChirpLayer n s (a 1) * fourierChirpLayer n s (a 0)

private theorem twoFourierChirpLayers_entryCorrelation {n m s : ℕ} (hnm : n ≤ m)
    (i i' j j' : Fin n) :
    uniformEntryCorrelation (twoFourierChirpLayers n s (m := m)) i i' j j' =
      if i = i' ∧ j = j' then (n : ℂ)⁻¹ else 0 := by
  let G := fourierChirpLayer n s (m := m)
  let e := Fin.consEquiv (fun _ : Fin 2 => Fin 4 → Fin m)
  rw [← entryCorrelation_equiv e]
  change uniformEntryCorrelation (fun ab : (Fin 4 → Fin m) × (Fin 1 → Fin 4 → Fin m) =>
    G (ab.2 0) * G ab.1) i i' j j' = _
  rw [entryCorrelation_comp (fun b : Fin 1 → Fin 4 → Fin m => G (b 0)) G]
  have hleft (k l : Fin n) : uniformEntryCorrelation (fun b : Fin 1 → Fin 4 → Fin m =>
      G (b 0)) i i' k l = uniformEntryCorrelation G i i' k l := by
    let e₁ : (Fin 1 → Fin 4 → Fin m) ≃ (Fin 4 → Fin m) :=
      { toFun := fun b => b 0
        invFun := fun a _ => a
        left_inv := fun b => funext fun k => congrArg b (Subsingleton.elim 0 k)
        right_inv := fun _ => rfl }
    exact entryCorrelation_equiv e₁ G i i' k l
  simp only [hleft, G, fourierChirpLayer_entryCorrelation hnm]
  by_cases hj : j = j'
  · subst j'
    simp [ite_mul, fourier_entry_norm, ← Finset.sum_mul, fourier_rows]
  · simp [hj]

/-- The three independently sampled layers, in the order used by the driven mixer. -/
def threeFourierChirpLayers (n s : ℕ) {m : ℕ} (a : Fin 3 → Fin 4 → Fin m) :
    Matrix (Fin n) (Fin n) ℂ :=
  fourierChirpLayer n s (a 2) * fourierChirpLayer n s (a 1) * fourierChirpLayer n s (a 0)

/-- The uniform three-layer entry correlation is the normalized matrix-unit delta. -/
theorem threeFourierChirpLayers_entryCorrelation {n m s : ℕ} (hnm : n ≤ m)
    (i i' j j' : Fin n) :
    uniformEntryCorrelation (threeFourierChirpLayers n s (m := m)) i i' j j' =
      if i = i' ∧ j = j' then (n : ℂ)⁻¹ else 0 := by
  let e := Fin.consEquiv (fun _ : Fin 3 => Fin 4 → Fin m)
  rw [← entryCorrelation_equiv e]
  change uniformEntryCorrelation (fun ab : (Fin 4 → Fin m) × (Fin 2 → Fin 4 → Fin m) =>
    twoFourierChirpLayers n s ab.2 * fourierChirpLayer n s ab.1) i i' j j' = _
  rw [entryCorrelation_comp]
  simp only [twoFourierChirpLayers_entryCorrelation hnm, fourierChirpLayer_entryCorrelation hnm]
  by_cases hi : i = i' <;> by_cases hj : j = j'
  · subst j'
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt j.isLt).ne'
    simp [hi, ite_mul, fourier_entry_norm, nsmul_eq_mul, hn]
  · simp [hj]
  · simp [hi]
  · simp [hi]

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}

/-- At a positive level, the mixer is the ordered product selected by the port chirps. -/
theorem mixer_eq_threeFourierChirpLayers (t : Schedule F d R s₀) (u : t.Port) (z : Draw t)
    {s : ℕ} (hs : 0 < s) :
    mixer t u z s = threeFourierChirpLayers (D d R s) s (z u).1 := by
  rw [mixer, ite_eq_right hs.ne']
  rfl

private theorem dimension_le_modulus (t : Schedule F d R s₀) (hR : 0 < R)
    {s : ℕ} (hs : s ≤ s₀) : D d R s ≤ t.modulus := by
  obtain ⟨_, _, hmod, _⟩ := t.layers
  have hsq : D d R s₀ ≤ D d R s₀ ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_self _
  have hfactor : D d R s₀ ^ 2 ≤ 32 * (1 + s₀) * D d R s₀ ^ 2 := by
    calc
      _ = 1 * D d R s₀ ^ 2 := (Nat.one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right (D d R s₀ ^ 2)
        (Nat.succ_le_of_lt (show 0 < 32 * (1 + s₀) by positivity))
  exact (dimension_mono d hR hs).trans (hsq.trans (hfactor.trans hmod.le))

/-- The mixer correlation under a uniform draw of the three chirps at a specified port. -/
theorem mixer_entryCorrelation_at_port (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port)
    (z : Draw t) {s : ℕ} (hs : 0 < s) (hs₀ : s ≤ s₀) (i i' j j' : Fin (D d R s)) :
    uniformEntryCorrelation
      (fun a : Fin 3 → Fin 4 → Fin t.modulus =>
        mixer t u (Function.update z u (a, (z u).2)) s) i i' j j' =
      if i = i' ∧ j = j' then (D d R s : ℂ)⁻¹ else 0 := by
  simpa only [mixer_eq_threeFourierChirpLayers t u _ hs, Function.update_self] using
    threeFourierChirpLayers_entryCorrelation (dimension_le_modulus t hR hs₀) i i' j j'

end QG.Scalar.Records
