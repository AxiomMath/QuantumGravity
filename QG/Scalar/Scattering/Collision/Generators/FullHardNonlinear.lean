import QG.Scalar.Scattering.Collision.Generators.FullOrderedPrice
import QG.Scalar.Scattering.Collision.Generators.FullTruncatedSmallPower
import QG.Scalar.Scattering.Collision.Occupation.MarkedCubicCount

/-! The nonlinear undated error on physical separated hard sectors. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

namespace FullCollisionCoreBounds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  (h : FullCollisionCoreBounds p A) (hreserve : OrdinaryBandReserve p A)

include hreserve in
theorem exists_fullCollision_hard_nonlinear_price {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ,
      ∀ᶠ D in 𝓝[>] (0 : ℝ), ∀ {P Q : ∀ n, Set (Shell n)}
        {U : Set (Shell r)} {V : Set (Shell s)},
      Hard U V → (∀ n, IsCompact (P n)) → (∀ n ≠ r, P n = ∅) →
      (∀ n ≠ s, Q n = ∅) → (∀ a ∈ P r, c.hbar • a ∈ U) → (∀ a ∈ Q s, c.hbar • a ∈ V) →
      ∀ (u : collisionCoreSubmodule x) (v : x.H.E),
      CollisionWaveSupported x P u → CollisionWaveSupported x Q v →
      boundedEnergy x D u → finiteCount x r u →
      ‖⟪v, ((show x.H.E from collision h.fullSignedRealization 1 (u : x.H.E)) - (u : x.H.E))⟫_ℂ / Complex.I -
        ⟪v, h.fullCoreOperator u⟫_ℂ‖ ≤
        C * (D^(r+s) * (1+|Real.log D|)^b) * ‖u‖ * ‖v‖ := by
  let d := r+s
  let J := Fin (d-1)
  have hm := cubicMarkedCountBound p A h.ratio_eq h.mark_radius
  choose K hK b hb using fun j : J => h.exists_truncatedCoreStep_hard_pairing_price hreserve hm
    hr hs (show 2 ≤ j.val+2 by omega)
  obtain ⟨δ, hδ, L, hL, hbPower⟩ := h.exists_truncatedCoreStep_small_power hreserve d r (d+1)
  let B := ∑ j : J, b j
  let T := ∑' j, ordinaryDegreeBudget 1 0 (Ioi (d+2)) j
  have hT : 0 ≤ T := tsum_nonneg (ordinaryDegreeBudget_nonneg zero_le_one _ _)
  let M := c.vertex^d*T
  have hM : 0 ≤ M := by unfold M; positivity [vertex_pos c]
  let m := 6*(d+1)+B
  refine ⟨2*M+L+∑ j : J, K j, add_nonneg (add_nonneg (by positivity) hL)
    (Finset.sum_nonneg fun j _ => hK j), m, ?_⟩
  have hb' := eventually_all.mpr hb
  filter_upwards [hb', Ioc_mem_nhdsGT hδ, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    Ioc_mem_nhdsGT (one_div_pos.mpr (vertex_pos c))]
    with D hD hBand hOne hvertex P Q U V hUV hP hP' hQ hU hV u v hu hv huD huN
  have hU' : c.vertex*D ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (vertex_pos c)).mp hvertex.2
  let W := 1+|Real.log D|
  have hW : 1 ≤ W := le_add_of_nonneg_right (abs_nonneg _)
  let w := D^d*W^m
  have hw : 0 ≤ w := by unfold w W; positivity [hBand.1]
  have hw₀ : D^d ≤ w := by
    have hp : (1 : ℝ) ≤ W^m := one_le_pow₀ hW
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (pow_nonneg hBand.1.le d)
  have hlog (j : ℕ) (hj : j ≤ m) : W^j ≤ W^m := pow_le_pow_right₀ hW hj
  have htail : (c.vertex * D)^((d : ℝ)+3/4) * T ≤ M * D^d := by
    have hp := Real.rpow_le_rpow_of_exponent_ge (mul_pos (vertex_pos c) hBand.1) hU'
      (show (d : ℝ) ≤ (d : ℝ)+3/4 by linarith)
    rw [Real.rpow_natCast, mul_pow] at hp
    exact (mul_le_mul_of_nonneg_right hp hT).trans_eq (by unfold M; ring)
  let F : x.H.E := show x.H.E from collision h.fullSignedRealization 1 (u : x.H.E)
  let S (k : ℕ) : x.H.E := ((k.factorial : ℝ)⁻¹) •
    (Complex.I ^ k • ((h.truncatedCoreStep hreserve d ^ k) u : x.H.E))
  let Z : x.H.E := ∑ k ∈ Finset.range (d+1), S k
  have hTaylor := h.fullCollision_truncated_taylor_remainder_le hreserve d d u
    hBand.1.le hU' huD huN
  have hpow : ‖((h.truncatedCoreStep hreserve d ^ (d+1)) u : x.H.E)‖ ≤ L*w*‖u‖ := by
    refine (hbPower D hBand u huD huN).trans ?_
    have hDpow := pow_le_pow_of_le_one hBand.1.le hOne.2 (show d ≤ 2*(d+1) by omega)
    have hWpow := hlog (6*(d+1)) (Nat.le_add_right _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul hDpow hWpow (by positivity) (pow_nonneg hBand.1.le d)) hL) (norm_nonneg _)
  have hrem : ‖F-Z‖ ≤ (M+L)*w*‖u‖ := by
    refine hTaylor.trans ?_
    have hfac : (1 : ℝ) ≤ ((d+1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (d+1)
    have hdiv := div_le_self (norm_nonneg ((h.truncatedCoreStep hreserve d ^ (d+1)) u : x.H.E)) hfac
    calc
      _ ≤ M*w*‖u‖ + L*w*‖u‖ := add_le_add
        (mul_le_mul_of_nonneg_right (htail.trans (mul_le_mul_of_nonneg_left hw₀ hM)) (norm_nonneg _))
        (hdiv.trans hpow)
      _ = _ := by ring
  have hstep : ‖(h.truncatedCoreStep hreserve d u : x.H.E) - h.fullCoreOperator u‖ ≤ M*w*‖u‖ := by
    have ht := h.ordinaryBandOperator_truncation_error hreserve d hBand.1.le hU'
    rw [h.ordinaryBandOperator_eq_selected_add hreserve (Iic (d+2)), add_sub_cancel_left, compl_Iic] at ht
    change ‖h.truncatedCoreOperator hreserve d u - h.fullCoreOperator u‖ ≤ _
    rw [h.truncatedCoreOperator_eq_full_sub hreserve d D u huD, sub_sub_cancel_left, norm_neg]
    exact ((h.selectedOrdinaryBandOperator hreserve (Ioi (d+2)) D).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (ht.trans (htail.trans (mul_le_mul_of_nonneg_left hw₀ hM))) (norm_nonneg _))
  have hS (j : J) : ‖⟪v, S (j.val+2)⟫_ℂ‖ ≤ K j*w*‖u‖*‖v‖ := by
    have hj := hD j hUV hP hP' hQ hU hV u v hu hv huD huN
    have hbj : b j ≤ m :=
      (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Nat.le_add_left B _)
    have hf : (1 : ℝ) ≤ ((j.val+2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (j.val+2)
    calc
      _ ≤ ‖⟪v, ((h.truncatedCoreStep hreserve d ^ (j.val+2)) u : x.H.E)⟫_ℂ‖ := by
        dsimp only [S]
        rw [← Complex.coe_smul, inner_smul_right, inner_smul_right, norm_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_trans zero_le_one hf)),
          norm_pow, Complex.norm_I, one_pow, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg (⟪v,
          ((h.truncatedCoreStep hreserve d ^ (j.val+2)) u : x.H.E)⟫_ℂ)) (inv_le_one_of_one_le₀ hf)
      _ ≤ _ := hj.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlog _ hbj)
          (pow_nonneg hBand.1.le d)) (hK j)) (norm_nonneg _)) (norm_nonneg _))
  have hZ : Z = (u : x.H.E) + Complex.I • (h.truncatedCoreStep hreserve d u : x.H.E) +
      ∑ j : J, S (j.val+2) := by
    unfold Z
    rw [show d+1 = 2+(d-1) by omega, Finset.sum_range_add, Finset.sum_range_succ,
      Finset.sum_range_one, ← Fin.sum_univ_eq_sum_range]
    simp only [S, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero,
      pow_one, Module.End.one_apply, one_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [add_comm]
  let G := (u : x.H.E) + Complex.I • h.fullCoreOperator u
  have hc : ‖⟪v, F-G⟫_ℂ‖ =
      ‖⟪v, F - (u : x.H.E)⟫_ℂ / Complex.I - ⟪v, h.fullCoreOperator u⟫_ℂ‖ := by
    unfold G
    simp only [inner_sub_right, inner_add_right, inner_smul_right]
    have hI := Complex.I_ne_zero
    have he : (⟪v, F⟫_ℂ - ⟪v, (u : x.H.E)⟫_ℂ) / Complex.I - ⟪v, h.fullCoreOperator u⟫_ℂ =
        (⟪v, F⟫_ℂ - (⟪v, (u : x.H.E)⟫_ℂ + Complex.I * ⟪v, h.fullCoreOperator u⟫_ℂ)) / Complex.I := by
      field_simp
      ring
    rw [he, norm_div, Complex.norm_I, div_one]
  have hZG : Z-G = Complex.I • ((h.truncatedCoreStep hreserve d u : x.H.E) -
      h.fullCoreOperator u) + ∑ j : J, S (j.val+2) := by
    rw [hZ, smul_sub]
    unfold G
    abel
  change ‖⟪v, F - (u : x.H.E)⟫_ℂ / Complex.I - ⟪v, h.fullCoreOperator u⟫_ℂ‖ ≤ _
  rw [← hc, show F-G = (F-Z)+(Z-G) by abel, inner_add_right, hZG, inner_add_right,
    inner_smul_right]
  calc
    _ ≤ ‖⟪v, F-Z⟫_ℂ‖ +
        (‖Complex.I * ⟪v, (h.truncatedCoreStep hreserve d u : x.H.E) - h.fullCoreOperator u⟫_ℂ‖ +
          ‖⟪v, ∑ j : J, S (j.val+2)⟫_ℂ‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ ‖v‖*((M+L)*w*‖u‖) + (‖v‖*(M*w*‖u‖) + ∑ j : J, K j*w*‖u‖*‖v‖) := by
      refine add_le_add ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hrem (norm_nonneg _))) ?_
      apply add_le_add
      · rw [norm_mul, Complex.norm_I, one_mul]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hstep (norm_nonneg _))
      · rw [inner_sum]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hS j)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
      change _ = (2*M+L+∑ j : J, K j)*w*‖u‖*‖v‖
      ring


end FullCollisionCoreBounds
end QG.Scalar.Scattering
