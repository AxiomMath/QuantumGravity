import QG.Scalar.Integration.LocalTests.RegisteredHitLabels
import QG.Scalar.Integration.LocalTests.RegisteredHitCompact

/-! A ball cut on specified mode slots multiplies the inner form by
one scalar on the entire summand, with arbitrary complementary slots. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {d n : ℕ} {e : Fin d → HitLeg} {a : HitLabel n d} {A : Finset (Fin n)}

private def retained (e : Fin d → HitLeg) (R : ℝ) : Option (Fin d) → ℝ
  | some j => ‖hitLegRestrict R (e j)‖ ^ 2
  | none => 1

private theorem product_cut (he : Orthonormal ℂ e) (hA : A ⊆ hitSlots a.val)
    (R : ℝ) {f g : Fin n → HitLeg} (hf : ∀ i, HitFactor e (a.val i) (f i))
    (hg : ∀ i, HitFactor e (a.val i) (g i)) :
    ⟪hitRestrict A R (hitProduct f), hitRestrict A R (hitProduct g)⟫_ℂ =
      (↑(∏ i ∈ A, retained e R (a.val i)) : ℂ) * ⟪hitProduct f,hitProduct g⟫_ℂ := by
  rw [hitRestrict_product, hitRestrict_product, hitProduct_inner, hitProduct_inner,
    Complex.ofReal_prod]
  have hw : ∏ i : Fin n, (if i ∈ A then (retained e R (a.val i) : ℂ) else 1) =
      ∏ i ∈ A, (retained e R (a.val i) : ℂ) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [← hw, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · have hsome := (Finset.mem_filter.mp (hA hi)).2
    have hfi := hf i
    have hgi := hg i
    cases h : a.val i with
    | none => simp [h] at hsome
    | some j =>
      rw [h] at hfi hgi
      rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, show f i = e j from hfi, show g i = e j from hgi]
      simp only [retained, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        he.norm_eq_one, Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_pow]
  · simp only [ite_eq_right hi, one_mul]

private theorem summand_cut (he : Orthonormal ℂ e) (hA : A ⊆ hitSlots a.val)
    (R : ℝ) {u v : HitTuple n} (hu : u ∈ hitSummand e a) (hv : v ∈ hitSummand e a) :
    ⟪hitRestrict A R u,hitRestrict A R v⟫_ℂ =
      (↑(∏ i ∈ A, retained e R (a.val i)) : ℂ) * ⟪u,v⟫_ℂ := by
  unfold hitSummand at hu hv
  induction hu, hv using Submodule.span_induction₂ with
  | mem_mem u v hu hv =>
    obtain ⟨f, hf, rfl⟩ := hu
    obtain ⟨g, hg, rfl⟩ := hv
    exact product_cut he hA R hf hg
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h h' =>
    rw [map_add, inner_add_left, h, h', inner_add_left, mul_add]
  | add_right _ _ _ _ _ _ h h' =>
    rw [map_add, inner_add_right, h, h', inner_add_right, mul_add]
  | smul_left _ _ _ _ _ h =>
    rw [map_smul, inner_smul_left, h, inner_smul_left, mul_left_comm]
  | smul_right _ _ _ _ _ h =>
    rw [map_smul, inner_smul_right, h, inner_smul_right, mul_left_comm]

/-- Capture any sixteen of the occupied slots, uniformly over the
unit sphere of the whole summand. -/
theorem hitSummand_tail (he : Orthonormal ℂ e) (hA : A ⊆ hitSlots a.val)
    (hCard : A.card = 16) {R δ : ℝ} (hδ : 0 ≤ δ)
    (hR : ∀ j, 1 - min 1 (δ^2 / 16) ≤ ‖hitLegRestrict R (e j)‖^2)
    {u : HitTuple n} (hu : u ∈ hitSummand e a) :
    ‖u - hitRestrict A R u‖ ≤ δ * ‖u‖ := by
  let t := min 1 (δ^2 / 16)
  have ht : t ≤ 1 := min_le_left _ _
  have hprod : 1 - δ^2 ≤ ∏ i ∈ A, retained e R (a.val i) := by
    calc
      _ ≤ 1 + (16 : ℕ) * (-t) := by
        have hl : t ≤ δ^2 / 16 := min_le_right _ _
        norm_num
        linarith only [hl]
      _ ≤ (1 + -t)^16 := one_add_mul_le_pow (by linarith only [ht]) _
      _ = ∏ _i ∈ A, (1 - t) := by rw [Finset.prod_const, hCard, sub_eq_add_neg]
      _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr ht) fun i hi => ?_
        have hsome := (Finset.mem_filter.mp (hA hi)).2
        cases h : a.val i with
        | none => simp [h] at hsome
        | some j => exact hR j
  have hNorm : ‖hitRestrict A R u‖^2 = (∏ i ∈ A, retained e R (a.val i)) * ‖u‖^2 := by
    have h := summand_cut he hA R hu hu
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_inj] at h
    exact h
  apply le_of_sq_le_sq _ (mul_nonneg hδ (norm_nonneg _))
  rw [mul_pow]
  linarith only [hitRestrict_pythagoras A R u, hNorm,
    mul_le_mul_of_nonneg_right hprod (sq_nonneg ‖u‖)]

end QG.Scalar.Integration.RegisteredNearby
