import QG.Scalar.Scattering.Collision.Generators.FullTruncatedTaylor

/-! Quadratic small-energy prices for the retained graph and its finite Taylor remainder. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel Recognition

namespace FullCollisionCoreBounds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  (h : FullCollisionCoreBounds p A) (hreserve : OrdinaryBandReserve p A)

theorem truncatedCoreOperator_eq_full_sub (d : ℕ) (D : ℝ) (u : collisionCoreSubmodule x)
    (hu : boundedEnergy x D u) :
    h.truncatedCoreOperator hreserve d u =
      h.fullCoreOperator u - h.selectedOrdinaryBandOperator hreserve (Ioi (d+2)) D u := by
  have hcut : energyCutCore D u = u := Subtype.ext ((energyCutCore_coe D u).trans hu)
  have he : h.ordinaryBandOperator D u = h.ordinaryCoreOperator u := by
    rw [h.ordinaryBandOperator_core, hcut]
  rw [h.truncatedCoreOperator_eq_band_add hreserve d D u hu, h.fullCoreOperator_eq_add,
    ← he, h.ordinaryBandOperator_eq_selected_add hreserve (Iic (d+2)), compl_Iic]
  change _ = h.baseCoreOperator u +
      (h.selectedOrdinaryBandOperator hreserve (Iic (d+2)) D u +
        h.selectedOrdinaryBandOperator hreserve (Ioi (d+2)) D u) -
      h.selectedOrdinaryBandOperator hreserve (Ioi (d+2)) D u
  abel

theorem exists_truncatedCoreOperator_small_bound (d : ℕ) :
    ∃ δ > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ D ∈ Ioc (0 : ℝ) δ, ∀ N (u : collisionCoreSubmodule x),
        boundedEnergy x D u → finiteCount x N u →
        ‖h.truncatedCoreOperator hreserve d u‖ ≤
          C * ((N : ℝ)+1) * (D^2 * (1+|Real.log D|)^6) * ‖u‖ := by
  obtain ⟨δ, hδ, K, hK, hbound⟩ := h.exists_small_graph_bound hreserve
  let S := Ioi (d+2)
  let R := ∑' j, ordinaryDegreeBudget 1 0 S j
  have hR : 0 ≤ R := tsum_nonneg (ordinaryDegreeBudget_nonneg zero_le_one _ _)
  refine ⟨min δ (1/c.vertex), lt_min hδ (by positivity [vertex_pos c]),
    K+c.vertex^2*R, by positivity, ?_⟩
  intro D hD N u hu hN
  rw [h.truncatedCoreOperator_eq_full_sub hreserve d D u hu]
  have hU : c.vertex*D ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (vertex_pos c)).mp (hD.2.trans (min_le_right _ _))
  have hfull : Graph h.fullSignedRealization.K.operator (u : x.H.E) (h.fullCoreOperator u) := by
    change Graph h.fullSignedSpectrum.operator (u : x.H.E) (h.fullCoreOperator u)
    rw [h.fullSignedSpectrum_operator]
    exact graphMem.mpr (LinearPMap.le_graph_of_le h.fullCoreOperator.le_closure
      (h.fullCoreOperator.mem_graph u))
  have hsmall := hbound D ⟨hD.1, hD.2.trans (min_le_left _ _)⟩ N _ _ hu hN hfull
  have htail : ‖h.selectedOrdinaryBandOperator hreserve S D‖ ≤ c.vertex^2*R*D^2 := by
    refine (h.selectedOrdinaryBandOperator_norm_le hreserve S hD.1.le).trans ?_
    have hh := ordinaryDegreeBudget_tsum_le_rpow
      (U := c.vertex*D) ⟨mul_nonneg (vertex_pos c).le hD.1.le, hU⟩ (q := 2) (by norm_num)
      S (fun j _ hj => by
        have he : (5 : ℝ) ≤ j := by exact_mod_cast hj
        linarith)
    refine hh.trans_eq ?_
    rw [Real.rpow_two, mul_pow]
    ring
  let W := D^2 * (1+|Real.log D|)^6
  have hWN : D^2 ≤ ((N : ℝ)+1)*W := by
    have hlog : (1 : ℝ) ≤ (1+|Real.log D|)^6 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one
        (le_add_of_nonneg_right (abs_nonneg (Real.log D))) 6
    have hN' : (1 : ℝ) ≤ (N : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    calc
      _ = 1 * (D^2 * 1) := by ring
      _ ≤ _ := by unfold W; gcongr
  calc
    _ ≤ ‖h.fullCoreOperator u‖ + ‖h.selectedOrdinaryBandOperator hreserve S D u‖ :=
      norm_sub_le _ _
    _ ≤ K * ((N : ℝ)+1) * W * ‖u‖ + (c.vertex^2*R*D^2) * ‖u‖ :=
      add_le_add hsmall (((h.selectedOrdinaryBandOperator hreserve S D).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right htail (norm_nonneg _)))
    _ ≤ K * ((N : ℝ)+1) * W * ‖u‖ + (c.vertex^2*R*(((N : ℝ)+1)*W)) * ‖u‖ := by
      gcongr
    _ = _ := by ring

/-- For fixed initial occupation and power, the next retained core vector costs
two small-energy powers per step. -/
theorem exists_truncatedCoreStep_small_power (d N m : ℕ) :
    ∃ δ > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ D ∈ Ioc (0 : ℝ) δ, ∀ u : collisionCoreSubmodule x,
        boundedEnergy x D u → finiteCount x N u →
        ‖((h.truncatedCoreStep hreserve d ^ m) u : x.H.E)‖ ≤
          C * (D^(2*m) * (1+|Real.log D|)^(6*m)) * ‖u‖ := by
  obtain ⟨δ, hδ, K, hK, hstep⟩ := h.exists_truncatedCoreOperator_small_bound hreserve d
  let C := K * (((N+m*(d+2) : ℕ) : ℝ)+1)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨δ, hδ, C^m, by positivity, ?_⟩
  intro D hD u hu hN
  let W := D^2 * (1+|Real.log D|)^6
  have hW : 0 ≤ W := by unfold W; positivity
  have hb (k : ℕ) (hk : k ≤ m) :
      ‖((h.truncatedCoreStep hreserve d ^ k) u : x.H.E)‖ ≤ (C*W)^k * ‖u‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      let y := (h.truncatedCoreStep hreserve d ^ k) u
      have hy := hstep D hD (N+k*(d+2)) y
        (h.truncatedCoreStep_energy hreserve d D u hu k)
        (h.truncatedCoreStep_count hreserve d N u hN k)
      rw [pow_succ', Module.End.mul_apply]
      refine hy.trans ?_
      have hn : (((N+k*(d+2) : ℕ) : ℝ)+1) ≤ (((N+m*(d+2) : ℕ) : ℝ)+1) := by
        gcongr
        exact hk.trans' (Nat.le_succ k)
      unfold C
      rw [pow_succ]
      calc
        _ ≤ (K * (((N+m*(d+2) : ℕ) : ℝ)+1) * W) * ‖(y : x.H.E)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hn hK) hW) (norm_nonneg _)
        _ ≤ _ := (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans_eq (by unfold C; ring)
  refine (hb m le_rfl).trans_eq ?_
  rw [mul_pow]
  unfold W
  rw [mul_pow (D^2), ← pow_mul, ← pow_mul]


end FullCollisionCoreBounds
end QG.Scalar.Scattering
