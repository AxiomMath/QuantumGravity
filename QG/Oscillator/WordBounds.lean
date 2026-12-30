import QG.Oscillator.Weights

/-! Uniform bounds for finite polynomial operators and their quadratic forms on the Hermite core. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Oscillator

open ScalarModel

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

/-- The sum of the absolute coefficients of the supplied word presentation. -/
def coeffNorm (q : SymbolPoly n) : ℝ := (q.map fun m => |m.1|).sum

theorem halfWeight_mono_norm {k j : ℕ} (hle : k ≤ j) (p : CorePoly n) :
    ‖core hh U (weight hh U (halfWeight k) p)‖ ≤
      ‖core hh U (weight hh U (halfWeight j) p)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [weight_norm_sq, weight_norm_sq]
  apply Finset.sum_le_sum
  intro m _
  have hbase : 1 ≤ Real.sqrt (1 + (level m : ℝ)) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hweight : halfWeight k m ≤ halfWeight j m := pow_le_pow_right₀ hbase hle
  have hk : 0 ≤ halfWeight k m := pow_nonneg (Real.sqrt_nonneg _) _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk hweight 2) (sq_nonneg _)

private theorem polyWord_cons (v : Variable n) (l : List (Variable n)) (p : CorePoly n) :
    polyWord hbar (v :: l) p = polyOp hbar v (polyWord hbar l p) := rfl

private theorem polyWord_append (l r : List (Variable n)) :
    polyWord hbar (l ++ r) = polyWord hbar l * polyWord hbar r := by
  rw [polyWord, List.map_append, List.prod_append]
  rfl

private theorem polyWord_bound (k d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : List (Variable n), l.length ≤ d → ∀ p,
      ‖core hh U (weight hh U (halfWeight k) (polyWord hbar l p))‖ ≤
        C * ‖core hh U (weight hh U (halfWeight (k + d)) p)‖ := by
  induction d generalizing k with
  | zero =>
    refine ⟨1, zero_lt_one, fun l hl p => ?_⟩
    have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    simp [polyWord]
  | succ d ih =>
    obtain ⟨C, hC, hbound⟩ := ih (k + 1)
    let c := 2 * scale hbar * (2 : ℝ)^k
    have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) (scale_pos hh).le) (by positivity)
    refine ⟨max 1 (c * C), zero_lt_one.trans_le (le_max_left _ _), fun l hl p => ?_⟩
    cases l with
    | nil =>
      change ‖core hh U (weight hh U (halfWeight k) p)‖ ≤ _
      exact (halfWeight_mono_norm hh U (Nat.le_add_right _ _) p).trans
        (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    | cons v l =>
      rw [polyWord_cons]
      have h := mul_le_mul_of_nonneg_left (hbound l (by simpa using hl) p) hc
      rw [show k + 1 + d = k + (d + 1) by omega, ← mul_assoc] at h
      exact (polyOp_bound hh U k v (polyWord hbar l p)).trans
        (h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

private theorem polyOrder_map_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : Module.End ℂ (CorePoly n) →ₗ[ℂ] E) {d : ℕ} {B : ℝ}
    (h : ∀ l : List (Variable n), l.length ≤ d → ‖T (polyWord hbar l)‖ ≤ B)
    (l : List (Variable n)) (hl : l.length ≤ d) : ‖T (polyOrder hbar l)‖ ≤ B := by
  rw [polyOrder, map_smul, norm_smul, norm_inv, Complex.norm_natCast, map_sum]
  calc
    _ ≤ (l.length.factorial : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin l.length), B :=
      mul_le_mul_of_nonneg_left
        (norm_sum_le_of_le _ (fun σ _ => h (List.ofFn fun i => l[σ i]) (by simpa using hl)))
        (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero l.length), one_mul]

private theorem polyQuant_map_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : Module.End ℂ (CorePoly n) →ₗ[ℂ] E) {d : ℕ} {B : ℝ}
    (h : ∀ l : List (Variable n), l.length ≤ d → ‖T (polyWord hbar l)‖ ≤ B)
    (q : SymbolPoly n) (hq : ∀ a ∈ q, a.2.length ≤ d) :
    ‖T (polyQuant hbar q)‖ ≤ coeffNorm q * B := by
  induction q with
  | nil => simp [polyQuant, coeffNorm]
  | cons a q ih =>
    have ha := polyOrder_map_bound T h a.2 (hq a (List.mem_cons_self ..))
    have hq' : ∀ a ∈ q, a.2.length ≤ d := fun b hb => hq b (List.mem_cons_of_mem _ hb)
    have he : polyQuant hbar (a :: q) = (a.1 : ℂ) • polyOrder hbar a.2 + polyQuant hbar q := rfl
    have hc : coeffNorm (a :: q) = |a.1| + coeffNorm q := rfl
    rw [he, hc, map_add, map_smul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih hq'))
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

/-- A degree bound controls the number of half-powers spent under polynomial quantization. -/
theorem polyQuant_bound (k d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : SymbolPoly n, (∀ a ∈ q, a.2.length ≤ d) → ∀ p,
      ‖core hh U (weight hh U (halfWeight k) (polyQuant hbar q p))‖ ≤
        C * coeffNorm q * ‖core hh U (weight hh U (halfWeight (k + d)) p)‖ := by
  obtain ⟨C, hC, hbound⟩ := polyWord_bound hh U k d
  refine ⟨C, hC, fun q hq p => ?_⟩
  let T : Module.End ℂ (CorePoly n) →ₗ[ℂ] H.E :=
    (core hh U).comp ((weight hh U (halfWeight k)).comp (LinearMap.applyₗ' ℂ p))
  have hb := polyQuant_map_bound T (fun l hl => hbound l hl p) q hq
  change ‖core hh U (weight hh U (halfWeight k) (polyQuant hbar q p))‖ ≤ _ at hb
  simpa only [← mul_assoc, mul_comm (coeffNorm q) C] using hb

private theorem polyWord_inner (l : List (Variable n)) (p r : CorePoly n) :
    ⟪core hh U p, core hh U (polyWord hbar l r)⟫_ℂ =
      ⟪core hh U (polyWord hbar l.reverse p), core hh U r⟫_ℂ := by
  induction l generalizing p with
  | nil => rfl
  | cons v l ih =>
    rw [polyWord_cons, ← core_symmetric, ih, List.reverse_cons, polyWord_append,
      Module.End.mul_apply, polyWord_cons]
    rfl

/-- A word of length at most (2j) can be split into two factors bounded by the same weight. -/
private theorem polyWord_form_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : List (Variable n), l.length ≤ 2*j → ∀ p,
      ‖⟪core hh U p, core hh U (polyWord hbar l p)⟫_ℂ‖ ≤
        C * ‖core hh U (weight hh U (halfWeight j) p)‖ ^ 2 := by
  obtain ⟨B, hB, hbound⟩ := polyWord_bound hh U 0 j
  refine ⟨B^2, pow_pos hB _, fun l hl p => ?_⟩
  have hnorm (r : List (Variable n)) (hr : r.length ≤ j) :
      ‖core hh U (polyWord hbar r p)‖ ≤
        B * ‖core hh U (weight hh U (halfWeight j) p)‖ := by
    have hzero : halfWeight (n := n) 0 = fun _ => (1 : ℝ) := by
      funext m
      exact pow_zero _
    simpa only [hzero, weight_one, Module.End.one_apply, zero_add] using hbound r hr p
  have htake : (l.take j).reverse.length ≤ j := by
    rw [List.length_reverse]
    exact List.length_take_le _ _
  have hdrop : (l.drop j).length ≤ j := by rw [List.length_drop]; omega
  conv_lhs => rw [← List.take_append_drop j l, polyWord_append, Module.End.mul_apply, polyWord_inner]
  calc
    _ ≤ ‖core hh U (polyWord hbar (l.take j).reverse p)‖ *
        ‖core hh U (polyWord hbar (l.drop j) p)‖ := norm_inner_le_norm _ _
    _ ≤ (B * ‖core hh U (weight hh U (halfWeight j) p)‖) *
        (B * ‖core hh U (weight hh U (halfWeight j) p)‖) :=
      mul_le_mul (hnorm _ htake) (hnorm _ hdrop) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The quadratic form spends at most half the degree on each side of the pairing. -/
theorem polyQuant_form_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : SymbolPoly n, (∀ a ∈ q, a.2.length ≤ 2*j) → ∀ p,
      ‖⟪core hh U p, core hh U (polyQuant hbar q p)⟫_ℂ‖ ≤
        C * coeffNorm q * ‖core hh U (weight hh U (halfWeight j) p)‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := polyWord_form_bound hh U j
  refine ⟨C, hC, fun q hq p => ?_⟩
  let T : Module.End ℂ (CorePoly n) →ₗ[ℂ] ℂ :=
    (innerSL ℂ (core hh U p)).toLinearMap.comp ((core hh U).comp (LinearMap.applyₗ' ℂ p))
  have hb := polyQuant_map_bound T (fun l hl => hbound l hl p) q hq
  change ‖⟪core hh U p, core hh U (polyQuant hbar q p)⟫_ℂ‖ ≤ _ at hb
  simpa only [← mul_assoc, mul_comm (coeffNorm q) C] using hb

end QG.Oscillator
