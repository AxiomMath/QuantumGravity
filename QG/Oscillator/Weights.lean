import QG.Oscillator.Basis

/-! Diagonal weights on the algebraic Hermite core and a weighted bound for each canonical letter. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace QG.Oscillator

open ScalarModel

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

/-- The algebraic basis of normalized Hermite polynomials. -/
def polyBasis : Module.Basis (Occupation n) ℂ (CorePoly n) :=
  Module.Basis.mk
    ((unitPoly_orthonormal hh U).linearIndependent.of_comp (core hh U))
    ((span_unitPoly hh U).ge)

theorem polyBasis_apply (m : Occupation n) : polyBasis hh U m = unitPoly hh U m :=
  Module.Basis.mk_apply _ _ m

/-- Multiplication by a real sequence in occupation coordinates. -/
def weight (a : Occupation n → ℝ) : Module.End ℂ (CorePoly n) :=
  (polyBasis hh U).constr ℂ fun m => (a m : ℂ) • unitPoly hh U m

theorem weight_unitPoly (a : Occupation n → ℝ) (m : Occupation n) :
    weight hh U a (unitPoly hh U m) = (a m : ℂ) • unitPoly hh U m := by
  rw [← polyBasis_apply hh U m]
  unfold weight
  rw [Module.Basis.constr_basis, polyBasis_apply]

theorem weight_one : weight hh U (fun _ => 1) = 1 := by
  apply (polyBasis hh U).ext
  intro m
  rw [polyBasis_apply, weight_unitPoly, Module.End.one_apply, Complex.ofReal_one, one_smul]

/-- The (k/2)-th power of one plus the total occupation. -/
def halfWeight {n : ℕ} (k : ℕ) (m : Occupation n) : ℝ :=
  (Real.sqrt (1 + (level m : ℝ))) ^ k

private theorem polyBasis_expansion (p : CorePoly n) :
    ∑ m ∈ ((polyBasis hh U).repr p).support,
      (polyBasis hh U).repr p m • unitPoly hh U m = p := by
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, polyBasis_apply] using
    (polyBasis hh U).linearCombination_repr p

private theorem weight_expansion (a : Occupation n → ℝ) (p : CorePoly n) :
    core hh U (weight hh U a p) =
      ∑ m ∈ ((polyBasis hh U).repr p).support,
        ((polyBasis hh U).repr p m * (a m : ℂ)) • core hh U (unitPoly hh U m) := by
  rw [weight, Module.Basis.constr_apply, Finsupp.sum, map_sum]
  simp only [map_smul, smul_smul]

private theorem norm_sq_orthonormal_sum {ι : Type*} {u : ι → H.E}
    (hu : Orthonormal ℂ u) (s : Finset ι) (c : ι → ℂ) :
    ‖∑ m ∈ s, c m • u m‖ ^ 2 = ∑ m ∈ s, ‖c m‖ ^ 2 := by
  apply Complex.ofReal_injective
  calc
    _ = ⟪∑ m ∈ s, c m • u m, ∑ m ∈ s, c m • u m⟫_ℂ := by
      simp
    _ = _ := by
      rw [hu.inner_sum, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem weight_norm_sq (a : Occupation n → ℝ) (p : CorePoly n) :
    ‖core hh U (weight hh U a p)‖ ^ 2 =
      ∑ m ∈ ((polyBasis hh U).repr p).support, (a m)^2 * ‖(polyBasis hh U).repr p m‖^2 := by
  rw [weight_expansion, norm_sq_orthonormal_sum (unitPoly_orthonormal hh U)]
  apply Finset.sum_congr rfl
  intro m _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]

theorem weight_form (a : Occupation n → ℝ) (p : CorePoly n) :
    (⟪core hh U p, core hh U (weight hh U a p)⟫_ℂ).re =
      ∑ m ∈ ((polyBasis hh U).repr p).support, a m * ‖(polyBasis hh U).repr p m‖^2 := by
  have hp : core hh U p = ∑ m ∈ ((polyBasis hh U).repr p).support,
      (polyBasis hh U).repr p m • core hh U (unitPoly hh U m) := by
    simpa only [weight_one, Module.End.one_apply, Complex.ofReal_one, mul_one] using
      weight_expansion hh U (fun _ => 1) p
  rw [hp, weight_expansion]
  rw [(unitPoly_orthonormal hh U).inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [← mul_assoc, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

private theorem halfWeight_nonneg (k : ℕ) (m : Occupation n) : 0 ≤ halfWeight k m := by
  unfold halfWeight
  positivity

private theorem halfWeight_mul_sqrt_le (k : ℕ) {m r : Occupation n} {t : ℝ}
    (hr : level r ≤ level m + 1) (ht : t ≤ 1 + (level m : ℝ)) :
    halfWeight k r * Real.sqrt t ≤ (2 : ℝ)^k * halfWeight (k + 1) m := by
  have hr' : (level r : ℝ) ≤ (level m : ℝ) + 1 := by exact_mod_cast hr
  have hbase : Real.sqrt (1 + (level r : ℝ)) ≤ 2 * Real.sqrt (1 + (level m : ℝ)) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) (level m)]
  calc
    _ ≤ (2 * Real.sqrt (1 + (level m : ℝ)))^k * Real.sqrt (1 + (level m : ℝ)) :=
      mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hbase k) (Real.sqrt_le_sqrt ht)
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by rw [halfWeight, mul_pow, pow_succ, mul_assoc]

private theorem shifted_norm_sq (s : Finset (Occupation n)) (f : Occupation n → Occupation n)
    (hf : Set.InjOn f ↑s) (c : Occupation n → ℂ) :
    ‖∑ m ∈ s, c m • core hh U (unitPoly hh U (f m))‖ ^ 2 = ∑ m ∈ s, ‖c m‖ ^ 2 := by
  rw [← Finset.sum_attach s (fun m => c m • core hh U (unitPoly hh U (f m))),
    ← Finset.sum_attach s (fun m => ‖c m‖ ^ 2)]
  have hu := (unitPoly_orthonormal hh U).comp (fun m : s => f m)
    (fun a b h => Subtype.ext (hf a.property b.property h))
  exact norm_sq_orthonormal_sum hu s.attach (fun m => c m)

private theorem weighted_ladder_bound (T : Module.End ℂ (CorePoly n)) (k : ℕ)
    (p : CorePoly n) (s : Finset (Occupation n)) (f : Occupation n → Occupation n)
    (t : Occupation n → ℝ) (hs : s ⊆ ((polyBasis hh U).repr p).support)
    (hf : Set.InjOn f ↑s)
    (hzero : ∀ m ∈ ((polyBasis hh U).repr p).support, m ∉ s → t m = 0)
    (hT : ∀ m, T (unitPoly hh U m) = (Real.sqrt (t m) : ℂ) • unitPoly hh U (f m))
    (hlevel : ∀ m ∈ s, level (f m) ≤ level m + 1)
    (ht : ∀ m ∈ s, t m ≤ 1 + (level m : ℝ)) :
    ‖core hh U (weight hh U (halfWeight k) (T p))‖ ≤
      (2 : ℝ)^k * ‖core hh U (weight hh U (halfWeight (k + 1)) p)‖ := by
  let b := (polyBasis hh U).repr p
  let c : Occupation n → ℂ := fun m => b m * (Real.sqrt (t m) : ℂ) * (halfWeight k (f m) : ℂ)
  have hsum : core hh U (weight hh U (halfWeight k) (T p)) =
      ∑ m ∈ s, c m • core hh U (unitPoly hh U (f m)) := by
    conv_lhs => rw [← polyBasis_expansion hh U p]
    simp only [map_sum, map_smul, hT, weight_unitPoly, smul_smul]
    symm
    apply Finset.sum_subset hs
    intro m hm hms
    simp [c, hzero m hm hms]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hsum, shifted_norm_sq hh U s f hf c, mul_pow, weight_norm_sq, Finset.mul_sum]
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hs ?_)
  · intro m hm
    have hc : ‖c m‖ ≤
        ((2 : ℝ)^k * halfWeight (k + 1) m) * ‖b m‖ := by
      calc
        ‖c m‖ = (halfWeight k (f m) * Real.sqrt (t m)) * ‖b m‖ := by
          simp only [c, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.norm_of_nonneg (halfWeight_nonneg _ _)]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (halfWeight_mul_sqrt_le k (hlevel m hm) (ht m hm)) (norm_nonneg _)
    have hn : 0 ≤ ((2 : ℝ)^k * halfWeight (k + 1) m) * ‖b m‖ :=
      mul_nonneg (mul_nonneg (by positivity) (halfWeight_nonneg _ _)) (norm_nonneg _)
    simpa only [mul_pow, mul_assoc] using (sq_le_sq₀ (norm_nonneg _) hn).mpr hc
  · intro m _ _
    positivity

private theorem weighted_create_bound (k : ℕ) (i : Fin n) (p : CorePoly n) :
    ‖core hh U (weight hh U (halfWeight k) (create hbar i p))‖ ≤
      (2 : ℝ)^k * ‖core hh U (weight hh U (halfWeight (k + 1)) p)‖ := by
  refine weighted_ladder_bound hh U (create hbar i) k p _ (fun m => m + step i)
    (fun m => (m i : ℝ) + 1) (fun _ h => h) ?_ ?_ (fun m => unitPoly_create hh U m i) ?_ ?_
  · intro a _ b _ h
    exact add_right_cancel h
  · intro m hm hms
    exact (hms hm).elim
  · intro m _
    exact (level_add_step m i).le
  · intro m _
    have hm : (m i : ℝ) ≤ (level m : ℝ) := by exact_mod_cast occupation_le_level m i
    linarith

private theorem weighted_annihilate_bound (k : ℕ) (i : Fin n) (p : CorePoly n) :
    ‖core hh U (weight hh U (halfWeight k) (annihilate hbar i p))‖ ≤
      (2 : ℝ)^k * ‖core hh U (weight hh U (halfWeight (k + 1)) p)‖ := by
  let s := ((polyBasis hh U).repr p).support.filter fun m => 0 < m i
  refine weighted_ladder_bound hh U (annihilate hbar i) k p s (fun m => m - step i)
    (fun m => (m i : ℝ)) (Finset.filter_subset _ _) ?_ ?_
    (fun m => unitPoly_annihilate hh U m i) ?_ ?_
  · intro a ha b hb h
    have ha' := tsub_add_cancel_of_le (step_le (Finset.mem_filter.mp ha).2)
    have hb' := tsub_add_cancel_of_le (step_le (Finset.mem_filter.mp hb).2)
    exact ha'.symm.trans ((congrArg (fun m : Occupation n => m + step i) h).trans hb')
  · intro m hm hms
    have hmi : ¬0 < m i := fun h => hms (Finset.mem_filter.mpr ⟨hm, h⟩)
    simp [Nat.eq_zero_of_not_pos hmi]
  · intro m _
    exact Nat.le_succ_of_le (Finset.sum_le_sum fun j _ => Nat.sub_le (m j) (step i j))
  · intro m _
    have hm : (m i : ℝ) ≤ (level m : ℝ) := by exact_mod_cast occupation_le_level m i
    linarith

/-- A single canonical letter spends one half-power of the number weight. -/
theorem polyOp_bound (k : ℕ) (v : Variable n) (p : CorePoly n) :
    ‖core hh U (weight hh U (halfWeight k) (polyOp hbar v p))‖ ≤
      (2 * scale hbar * 2^k) * ‖core hh U (weight hh U (halfWeight (k + 1)) p)‖ := by
  cases v with
  | inl i =>
    rw [q_ladders hh, map_smul, map_add, map_smul, map_add, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (scale_pos hh).le]
    calc
      _ ≤ scale hbar * (‖core hh U (weight hh U (halfWeight k) (annihilate hbar i p))‖ +
          ‖core hh U (weight hh U (halfWeight k) (create hbar i p))‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (scale_pos hh).le
      _ ≤ _ := by
        apply le_trans (mul_le_mul_of_nonneg_left
          (add_le_add (weighted_annihilate_bound hh U k i p) (weighted_create_bound hh U k i p))
          (scale_pos hh).le)
        ring_nf
        rfl
  | inr i =>
    simp only [p_ladders hh, map_smul, map_sub, norm_smul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (scale_pos hh).le]
    calc
      _ ≤ scale hbar * (‖core hh U (weight hh U (halfWeight k) (create hbar i p))‖ +
          ‖core hh U (weight hh U (halfWeight k) (annihilate hbar i p))‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (scale_pos hh).le
      _ ≤ _ := by
        apply le_trans (mul_le_mul_of_nonneg_left
          (add_le_add (weighted_create_bound hh U k i p) (weighted_annihilate_bound hh U k i p))
          (scale_pos hh).le)
        ring_nf
        rfl

end QG.Oscillator
