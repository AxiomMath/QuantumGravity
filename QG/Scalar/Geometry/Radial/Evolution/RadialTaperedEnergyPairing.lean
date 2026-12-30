import QG.Scalar.Geometry.Radial.Regularity.RadialHighForcedEnergy

/-! Transport of the physical weighted energy through a self-adjoint taper. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

/-- Moving the outer taper to the weighted test leaves the symmetrized
principal pairing of the tapered state and one energy commutator.
All three specified bounds are in the unweighted quadratic slot sum. -/
theorem radial_tapered_energy_pairing {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →L[ℝ] E) (S : ι → E →L[ℝ] E)
    (hP : ∀ f g, ⟪P f,g⟫_ℝ = ⟪f,P g⟫_ℝ)
    (hS : ∀ i f g, ⟪S i f,g⟫_ℝ = ⟪f,S i g⟫_ℝ)
    (u v R : ι → E) (A B C D : ℝ)
    (hPrincipal : |2 * ∑ i, ⟪S i (P (u i)), S i (v i)⟫_ℝ| ≤ A * ∑ i, ‖u i‖ ^ 2)
    (hComm : (∑ i, ‖P (S i (S i (v i))) - S i (S i (P (v i)))‖ ^ 2) ≤ B * ∑ i, ‖u i‖ ^ 2)
    (hTime : (∑ i, ‖R i‖ ^ 2) ≤ C * ∑ i, ‖u i‖ ^ 2)
    (hWeight : (∑ i, ‖S i (u i)‖ ^ 2) ≤ D * ∑ i, ‖u i‖ ^ 2) :
    |2 * ∑ i, ⟪S i (u i), S i (P (v i)) + R i⟫_ℝ| ≤
      (A + 1 + B + D + C) * ∑ i, ‖u i‖ ^ 2 := by
  let e (i : ι) := P (S i (S i (v i))) - S i (S i (P (v i)))
  have hPair (i : ι) :
      ⟪S i (u i), S i (P (v i)) + R i⟫_ℝ =
        ⟪S i (P (u i)), S i (v i)⟫_ℝ - ⟪u i, e i⟫_ℝ +
          ⟪S i (u i),R i⟫_ℝ := by
    rw [inner_add_right,hS i (u i) (S i (P (v i))),hS i (P (u i)),hP]
    dsimp only [e]
    rw [inner_sub_right]
    ring
  have hYoung (f g : E) : (2 : ℝ) * |⟪f,g⟫_ℝ| ≤ ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
    have h := abs_real_inner_le_norm f g
    nlinarith only [h,sq_nonneg (‖f‖-‖g‖)]
  have hSum (f g : ι → E) :
      |2 * ∑ i, ⟪f i,g i⟫_ℝ| ≤ (∑ i, ‖f i‖ ^ 2) + ∑ i, ‖g i‖ ^ 2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2),← Finset.sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hYoung (f i) (g i)
  have he := (hSum u e).trans (add_le_add le_rfl hComm)
  have ht := (hSum (fun i => S i (u i)) R).trans (add_le_add hWeight hTime)
  calc
    _ = |(2 * ∑ i, ⟪S i (P (u i)), S i (v i)⟫_ℝ) - (2 * ∑ i, ⟪u i,e i⟫_ℝ) +
        2 * ∑ i, ⟪S i (u i),R i⟫_ℝ| := by
      simp only [hPair,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_add,mul_sub]
    _ ≤ |2 * ∑ i, ⟪S i (P (u i)), S i (v i)⟫_ℝ| + |2 * ∑ i, ⟪u i,e i⟫_ℝ| +
        |2 * ∑ i, ⟪S i (u i),R i⟫_ℝ| := (abs_add_le _ _).trans
          (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := (add_le_add (add_le_add hPrincipal he) ht).trans_eq (by ring)

/-- A single commutator estimate for the diagonal weight and ordinary
Leibniz correction bounds its application to a first-order system's
principal term, using the physical derivative of the product. -/
theorem radial_taper_commutator_principal_bound {κ ι E : Type*}
    [Fintype κ] [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P H : E →L[ℝ] E) (F dF : κ → ι → E) (D : κ → ι → E)
    (R : E) {C G : ℝ}
    (hR : ‖(P ∘L H - H ∘L P) R‖ ≤ C)
    (hDer : ∀ k j, ‖(P ∘L H - H ∘L P) (D k j)‖ ≤ G)
    (hLower : ∀ k j, ‖(P ∘L H - H ∘L P) (dF k j)‖ ≤ G)
    (hProd : ∀ k j, F k j = D k j - dF k j) :
    ‖(P ∘L H - H ∘L P) (R + ∑ k, ∑ j, F k j)‖ ≤
      C + (Fintype.card κ : ℝ) * (Fintype.card ι : ℝ) * (2*G) := by
  let T := P ∘L H - H ∘L P
  change ‖T (R + ∑ k, ∑ j, F k j)‖ ≤ _
  rw [map_add,map_sum]
  refine (norm_add_le _ _).trans (add_le_add hR ?_)
  calc
    _ ≤ ∑ k, ‖T (∑ j, F k j)‖ := norm_sum_le _ _
    _ ≤ ∑ k : κ, ∑ j : ι, (2*G) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [hProd,map_sub]
      exact (norm_sub_le _ _).trans ((add_le_add (hDer k j) (hLower k j)).trans_eq (by ring))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

end QG.Scalar.Geometry.Dirichlet
