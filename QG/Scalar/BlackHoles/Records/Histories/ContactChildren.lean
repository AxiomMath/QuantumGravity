import QG.Scalar.BlackHoles.Records.Histories.MixerCross

/-! Conditional two-copy bounds for a batch of actual vacuum-contact children
at a common output level. Parents at distinct levels share one port setting. -/

noncomputable section
open scoped Classical ComplexConjugate Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}

theorem vacuumContactChild_frobenius_at_port (t : Schedule F d R s₀) (hR : 0 < R)
    (u : t.Port) (z : Draw t) {s e : ℕ} (hs : s ≤ s₀) (k : ℕ)
    (he : s - k*t.freq u = e) (X : Matrix (Fin (D d R s)) (Fin (D d R s)) ℂ) :
    let p := contactLaw t u s k
    (uniformAverage (fun a : Fin 3 → Fin 4 → Fin t.modulus =>
      (‖vacuumContactChildAtEnd t u (Function.update z u (a,(z u).2)) k he X‖ ^ 2 : ℝ))).re ≤
      (p^2 + 2 * (p / (D d R s : ℝ))) * ‖X‖ ^ 2 + (p / (D d R s : ℝ)) * ‖Matrix.trace X‖ ^ 2 := by
  subst e
  dsimp only
  simp only [vacuumContactChildAtEnd, vacuumContactMatrixAtEnd_rfl, vacuumContactMatrix_update]
  exact vacuumContact_frobenius_body_bound_at_port t hR u z hs k X

/-- The full conditional Frobenius bound after adding all the children into
one end level. The diagonal terms retain their exact quadratic probability
coefficient, and the cross terms use the traces of the respective parents. -/
theorem vacuumContact_children_frobenius (t : Schedule F d R s₀) (hR : 0 < R)
    (u : t.Port) (z : Draw t) (e : ℕ) {I : Type*} [Fintype I]
    (s : I → ℕ) (hs : ∀ i, s i ≤ s₀) (hs_inj : Function.Injective s)
    (k : I → ℕ) (he : ∀ i, s i - k i*t.freq u = e)
    (X : ∀ i, Matrix (Fin (D d R (s i))) (Fin (D d R (s i))) ℂ) :
    let p i := contactLaw t u (s i) (k i)
    let C (a : Fin 3 → Fin 4 → Fin t.modulus) (i : I) :=
      vacuumContactChildAtEnd t u (Function.update z u (a,(z u).2)) (k i) (he i) (X i)
    (uniformAverage (fun a => (‖∑ i, C a i‖ ^ 2 : ℝ))).re ≤
      (∑ i, (((p i)^2 + 2 * (p i / (D d R (s i) : ℝ))) * ‖X i‖ ^ 2 +
        (p i / (D d R (s i) : ℝ)) * ‖Matrix.trace (X i)‖ ^ 2)) +
      (∑ i, ‖Matrix.trace (X i)‖)^2 / (D d R e : ℝ) := by
  let C (a : Fin 3 → Fin 4 → Fin t.modulus) (i : I) :=
    vacuumContactChildAtEnd t u (Function.update z u (a,(z u).2)) (k i) (he i) (X i)
  let p i := contactLaw t u (s i) (k i)
  let b i := (p i ^ 2 + 2 * (p i / (D d R (s i) : ℝ))) * ‖X i‖ ^ 2 +
    (p i / (D d R (s i) : ℝ)) * ‖Matrix.trace (X i)‖ ^ 2
  let w i := ‖Matrix.trace (X i)‖
  let A i j := uniformAverage (fun a => Matrix.trace (C a i * (C a j)ᴴ))
  have hnorm (a) : ((‖∑ i, C a i‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, Matrix.trace (C a i * (C a j)ᴴ) := by
    rw [← plateTrace_frobenius_sq]
    simp only [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_comm
  have hpair (i j : I) : (A i j).re ≤ (if i = j then b i else 0) + w i * w j / (D d R e : ℝ) := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      have h := vacuumContactChild_frobenius_at_port t hR u z (hs i) (k i) (he i) (X i)
      change (uniformAverage (fun a => (‖C a i‖ ^ 2 : ℝ))).re ≤ b i at h
      have hd : A i i = uniformAverage (fun a => (‖C a i‖ ^ 2 : ℝ)) := by
        simp only [A, plateTrace_frobenius_sq]
      rw [hd]
      exact h.trans (le_add_of_nonneg_right (by dsimp [w]; positivity))
    · rw [ite_eq_right hij, zero_add]
      have h := vacuumContact_cross_trace_norm_le_at_port t hR u z (hs i) (hs j)
        (fun heq => hij (hs_inj heq)) (k i) (k j) (he i) (he j) (X i) (X j)
      change ‖A i j‖ ≤ w i * w j / (D d R (s i) : ℝ) at h
      have hs' : e ≤ s i := (he i) ▸ Nat.sub_le (s i) (k i*t.freq u)
      refine (Complex.re_le_norm _).trans (h.trans ?_)
      apply div_le_div_of_nonneg_left (by dsimp [w]; positivity)
        (by exact_mod_cast dim_pos d R e)
      exact_mod_cast dimension_mono d hR hs'
  change (uniformAverage (fun a => (‖∑ i, C a i‖ ^ 2 : ℝ))).re ≤
    (∑ i, b i) + (∑ i, w i)^2 / (D d R e : ℝ)
  simp only [hnorm, stepAverage_sum, Complex.re_sum]
  calc
    _ ≤ ∑ i, ∑ j, ((if i = j then b i else 0) + w i * w j / (D d R e : ℝ)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp only [pow_two, Fintype.sum_mul_sum, Finset.sum_div]

end QG.Scalar.Records
