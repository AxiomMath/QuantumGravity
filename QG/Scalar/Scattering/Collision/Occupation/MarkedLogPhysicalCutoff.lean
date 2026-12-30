import QG.Scalar.Scattering.Collision.Occupation.MarkedLogDerivative
import QG.Scalar.Scattering.Collision.Occupation.MarkedCutoff

/-! Log-radial differentiation of the actual marked cutoff. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private abbrev MarkedAngleCutIndex :=
  (Fin 2 × Bool) ⊕ (Fin 2 × (Bool ⊕ Fin 2))

private theorem markedAngle_mem_Icc (v u : Space3) :
    1 - ⟪unitDirection v, unitDirection u⟫_ℝ ∈ Icc (0 : ℝ) 2 := by
  have h : |⟪unitDirection v, unitDirection u⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans (by
      simpa using mul_le_mul (norm_unitDirection_le_one v) (norm_unitDirection_le_one u)
        (norm_nonneg _) zero_le_one)
  have h := abs_le.mp h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem finTwo_equiv_erase (a : Fin 3) :
    Nonempty (Fin 2 ≃ ↥(Finset.univ.erase a)) := by
  have hc : Fintype.card ↥(Finset.univ.erase a) = 2 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ a)]
    norm_num
  exact Fintype.card_eq.mp (by simpa only [Fintype.card_fin] using hc.symm)

/-- All log-radial derivatives of the physical cutoff multiplied by the
chosen dilation degree are uniformly bounded in the two shell shapes and
the base mass. The constant depends on the fixed cutoff, degree and order. -/
theorem exists_bound_iteratedDeriv_markedRadialWindow (A : CollisionData) (d : ℝ) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : Constants) (p : Shell 2) (q : Shell 3) (a : Fin 3) (m : ℝ),
      0 < m →
      |iteratedDeriv k (fun h : ℝ => Real.exp (d*h) *
        markedRadialWindow A c p q a (m * Real.exp h)) 0| ≤ K := by
  obtain ⟨K, hK, h⟩ := exists_bound_iteratedDeriv_markedCutoff (ι := MarkedAngleCutIndex) A d 2 k
  refine ⟨K, hK, ?_⟩
  intro c p q a m hm
  classical
  let e := (finTwo_equiv_erase a).some
  let z := c.vertex * m
  let ρ := ‖q a‖
  let ℓ := 1 + Real.log (1 / z)
  let θ (v u : Space3) : ℝ := 1 - ⟪unitDirection v, unitDirection u⟫_ℝ
  let hardArg (v : Space3) : ℝ := 12 * ‖v‖ - 2
  let inArg (i : Fin 2) (t : Bool) : ℝ × ℝ :=
    match t with
    | false => (hardArg (p i), 0)
    | true => (ℓ * θ (q a) (p i), θ (q a) (p i))
  let outArg (j : Fin 3) (t : Bool ⊕ Fin 2) : ℝ × ℝ :=
    match t with
    | Sum.inl false => (hardArg (q j), 0)
    | Sum.inl true => (ℓ * θ (q a) (q j), θ (q a) (q j))
    | Sum.inr i => (ℓ * θ (p i) (q j), θ (p i) (q j))
  let params : MarkedAngleCutIndex → ℝ × ℝ :=
    Sum.elim (fun x => inArg x.1 x.2) (fun x => outArg (e x.1).val x.2)
  let u := Prod.fst ∘ params
  let v := Prod.snd ∘ params
  have hv : ∀ i, v i ∈ Icc 0 2 := by
    rintro (⟨i, t⟩ | ⟨j, t⟩)
    · cases t
      · simp [v, params, inArg]
      · exact markedAngle_mem_Icc (q a) (p i)
    · cases t with
      | inl b =>
        cases b
        · simp [v, params, outArg]
        · exact markedAngle_mem_Icc (q a) (q (e j).val)
      | inr i => exact markedAngle_mem_Icc (p i) (q (e j).val)
  have hz : 0 < z := mul_pos (vertex_pos c) hm
  have hR := A.decreasing.2.2
  let α := 2 * (z / A.Rs)
  let β := ρ / z^6
  let γ := z^4 / ρ
  have ha : 0 ≤ α := by unfold α; positivity
  have hb : 0 ≤ β := div_nonneg (norm_nonneg _) (pow_nonneg hz.le _)
  have hc : 0 ≤ γ := div_nonneg (pow_nonneg hz.le _) (norm_nonneg _)
  suffices he : (fun h : ℝ => Real.exp (d*h) *
      markedRadialWindow A c p q a (m * Real.exp h)) =
    fun h => Real.exp (d*h) * (1 - A.χ (Real.exp h * α)) *
      A.χ (Real.exp (-6*h) * β) * A.χ (Real.exp (4*h) * γ) *
      ∏ i, A.χ (u i-h*v i) by
    rw [he]
    exact h α β γ ha hb hc u v hv
  funext t
  have hz' : c.vertex * (m * Real.exp t) = z * Real.exp t := by dsimp [z]; ring
  have hlog : 1 + Real.log (1 / (z * Real.exp t)) = ℓ - t := by
    unfold ℓ
    rw [one_div, Real.log_inv, Real.log_mul hz.ne' (Real.exp_pos t).ne', Real.log_exp,
      one_div, Real.log_inv]
    ring
  have hβ : ‖q a‖ / (z * Real.exp t)^6 = Real.exp (-6*t) * β := by
    dsimp only [β, ρ]
    rw [mul_pow, ← Real.exp_nat_mul, show (-6*t) = -(6*t) by ring, Real.exp_neg]
    simp only [Nat.cast_ofNat, div_eq_mul_inv, mul_inv]
    ring
  have hγ : (z * Real.exp t)^4 / ‖q a‖ = Real.exp (4*t) * γ := by
    dsimp only [γ, ρ]
    rw [mul_pow, ← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat, div_eq_mul_inv]
    ring
  have hα : 2 * (z * Real.exp t / A.Rs) = Real.exp t * α := by
    unfold α
    ring
  unfold markedRadialWindow CollisionData.zeta
  simp only [hz', hlog, hα, hβ, hγ]
  let H (a b : ℝ) := A.χ (a - t*b)
  have hi (i : Fin 2) : (∏ x : Bool, H (inArg i x).1 (inArg i x).2) =
      A.χ (hardArg (p i)) * A.χ ((ℓ-t) * θ (q a) (p i)) := by
    rw [Fintype.prod_bool]
    simp only [H, inArg, mul_zero, sub_zero]
    rw [show ℓ * θ (q a) (p i) - t * θ (q a) (p i) = (ℓ-t) * θ (q a) (p i) by ring]
    ac_rfl
  have ho (j : Fin 3) : (∏ x : Bool ⊕ Fin 2, H (outArg j x).1 (outArg j x).2) =
      A.χ (hardArg (q j)) * A.χ ((ℓ-t) * θ (q a) (q j)) *
        ∏ i : Fin 2, A.χ ((ℓ-t) * θ (p i) (q j)) := by
    rw [Fintype.prod_sum_type]
    have hh (v : Space3) : ℓ * θ v (q j) - t * θ v (q j) = (ℓ-t) * θ v (q j) := by ring
    rw [Fintype.prod_bool]
    simp only [H, outArg, mul_zero, sub_zero, hh]
    ac_rfl
  have hprod : (∏ i : MarkedAngleCutIndex, A.χ (u i-t*v i)) =
      (∏ i : Fin 2, A.χ (hardArg (p i)) * A.χ ((ℓ-t) * θ (q a) (p i))) *
        ∏ j ∈ Finset.univ.erase a, A.χ (hardArg (q j)) * A.χ ((ℓ-t) * θ (q a) (q j)) *
          ∏ i : Fin 2, A.χ ((ℓ-t) * θ (p i) (q j)) := by
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
    change (∏ i : Fin 2, ∏ t : Bool, H (inArg i t).1 (inArg i t).2) *
      (∏ j : Fin 2, ∏ t : Bool ⊕ Fin 2, H (outArg (e j).val t).1 (outArg (e j).val t).2) = _
    simp_rw [hi, ho]
    congr 1
    rw [← Finset.prod_coe_sort (Finset.univ.erase a)]
    exact Equiv.prod_comp e (fun j : ↥(Finset.univ.erase a) =>
      A.χ (hardArg (q j.val)) * A.χ ((ℓ-t) * θ (q a) (q j.val)) *
        ∏ i : Fin 2, A.χ ((ℓ-t) * θ (p i) (q j.val)))
  rw [hprod]
  simp only [hardArg, θ]
  ac_rfl

end QG.Scalar.Scattering
