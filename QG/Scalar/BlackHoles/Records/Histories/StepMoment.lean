import QG.Scalar.BlackHoles.Records.Histories.Step

/-! The averaged sesquilinear form of one driven step. -/

noncomputable section
open scoped Classical ComplexConjugate

namespace QG.Scalar.Records
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven

theorem stepAverage_sum {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℂ) :
    uniformAverage (fun a => ∑ b, f a b) = ∑ b, uniformAverage (fun a => f a b) := by
  unfold uniformAverage
  rw [Finset.sum_comm, Finset.mul_sum]

theorem stepAverage_mul_left {α : Type*} [Fintype α] (c : ℂ) (f : α → ℂ) :
    uniformAverage (fun a => c * f a) = c * uniformAverage f := by
  unfold uniformAverage
  rw [← Finset.mul_sum, mul_left_comm]

theorem stepAverage_const {α : Type*} [Fintype α] [Nonempty α] (c : ℂ) :
    uniformAverage (fun _ : α => c) = c := by
  have hcard : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [uniformAverage, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hcard, one_mul]

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}

/-- Uniformly sampling the chirps at the active port multiplies the step's
incoming sesquilinear form by the scalar contact law. -/
theorem stepVector_moment (t : Schedule F d R s₀) (u : t.Port) (z : Draw t)
    (hR : 0 < R) {s : ℕ} (hs : s ≤ s₀) (k : ℕ) (v w : ℕ → ℂ) :
    uniformAverage (fun a : Fin 3 → Fin 4 → Fin t.modulus =>
      levelPair d R (s - k * t.freq u)
        (stepVector t u (Function.update z u (a, (z u).2)) s k v)
        (stepVector t u (Function.update z u (a, (z u).2)) s k w)) =
      (contactLaw t u s k : ℂ) * levelPair d R s v w := by
  let X (a : Fin 3 → Fin 4 → Fin t.modulus) :=
    mixer t u (Function.update z u (a, (z u).2)) s
  have hX (b i j : Fin (D d R s)) :
      uniformEntryCorrelation X b b i j = if i = j then (D d R s : ℂ)⁻¹ else 0 := by
    rcases Nat.eq_zero_or_pos s with rfl | hspos
    · have hd := zeroLevel d R
      have he (i j : Fin (D d R 0)) : i = j := by
        apply Fin.ext
        have hi := i.isLt
        have hj := j.isLt
        omega
      have hm : 0 < t.modulus := Nat.zero_lt_of_lt t.layers.choose_spec.2.1
      have : Nonempty (Fin 3 → Fin 4 → Fin t.modulus) := ⟨fun _ _ => ⟨0, hm⟩⟩
      simp [X, uniformEntryCorrelation, mixer, Matrix.one_apply, hd, stepAverage_const]
      rw [ite_eq_left (he b j), ite_eq_left (he b i), ite_eq_left (he i j)]
    · simpa only [X, true_and, eq_self] using
        mixer_entryCorrelation_at_port t hR u z hspos hs b b i j
  have hcontract (b : Fin (D d R s)) :
      uniformAverage (fun a =>
        (∑ i : Fin (D d R s), X a b i * v i.val) *
          conj (∑ j : Fin (D d R s), X a b j * w j.val)) =
        (D d R s : ℂ)⁻¹ * levelPair d R s v w := by
    have hexpand (a : Fin 3 → Fin 4 → Fin t.modulus) :
        (∑ i : Fin (D d R s), X a b i * v i.val) *
          conj (∑ j : Fin (D d R s), X a b j * w j.val) =
        ∑ i : Fin (D d R s), ∑ j : Fin (D d R s),
          (v i.val * conj (w j.val)) * (X a b i * conj (X a b j)) := by
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    calc
      _ = ∑ i : Fin (D d R s), ∑ j : Fin (D d R s),
          (v i.val * conj (w j.val)) * uniformEntryCorrelation X b b i j := by
        simp only [hexpand, stepAverage_sum, uniformEntryCorrelation]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          stepAverage_mul_left _ _
      _ = _ := by
        simp only [hX, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [levelPair, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hlaw :
      (contactLaw t u s k : ℂ) =
        (∑ b : Fin (D d R s), (‖contact t u s b.val 0 k‖ ^ 2 : ℝ) : ℂ) *
          (D d R s : ℂ)⁻¹ := by
    rw [contactLaw_eq_average t u hR.ne' hs k, ← Fin.sum_univ_eq_sum_range]
    push_cast
    rw [div_eq_mul_inv]
  conv_lhs =>
    simp only [stepVector_pair t hR u _ hs k v w, mul_assoc, stepAverage_sum]
  change (∑ b : Fin (D d R s), uniformAverage (fun a =>
    (‖contact t u s b.val 0 k‖ ^ 2 : ℝ) *
      ((∑ i : Fin (D d R s), X a b i * v i.val) *
        conj (∑ j : Fin (D d R s), X a b j * w j.val)))) = _
  simp_rw [stepAverage_mul_left, hcontract, ← mul_assoc]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← hlaw]

end QG.Scalar.Records
