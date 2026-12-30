import QG.Scalar.Laboratory.Newton.Probes.NewtonHitResidual

/-! Norm transfers from selected columns to the physical position tests. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Scalar.Laboratory
open private hit_contraction from QG.Scalar.Laboratory.Newton.Probes.NewtonHitResidual
open private stone_zero from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- The position test captures the placed vector both before and after
the bounded middle operator. -/
theorem broad_position_transfer (Q R A M T H : Op completedHilbert)
    {y z : completedHilbert.E} {ε D B : ℝ}
    (hε : 0 ≤ ε) (hD : 0 ≤ D) (hB : 1 ≤ B)
    (hQ : IsStarProjection Q) (hR : IsStarProjection R)
    (hA : ‖A‖ ≤ 1) (hM : ‖M‖ ≤ 1) (hT : ‖T‖ ≤ B) (hH : ‖H‖ ≤ 1)
    (hy : ‖y‖ ≤ D) (ha : ‖y - A y‖ ≤ ε*D) (ht : ‖y - Q y‖ ≤ ε*D)
    (hz : ‖z - y‖ ≤ ε*D) (hr : ‖(1-R) * (Q*A*Q)‖ ≤ 2*ε)
    (h₁ : ‖(1-H) * (M * (R*Q))‖ ≤ ε)
    (h₂ : ‖(1-H) * (T * (M * (R*Q)))‖ ≤ ε) :
    ‖H (M z) - M z‖ ≤ 20*ε*D ∧ ‖H (T (M z)) - T (M z)‖ ≤ 20*B*ε*D := by
  let F : Op completedHilbert := (1-R) * Q
  let G : Op completedHilbert := (1-R) * (Q*A*Q)
  have hTail : ‖y - A (Q y)‖ ≤ 2*ε*D := by
    rw [show y - A (Q y) = (y - A y) + A (y - Q y) by rw [map_sub]; abel]
    exact (norm_add_le _ _).trans ((add_le_add ha ((hit_contraction hA _).trans ht)).trans_eq (by ring))
  have hG : ‖G y‖ ≤ 2*ε*D :=
    (G.le_of_opNorm_le hr y).trans (mul_le_mul_of_nonneg_left hy (mul_nonneg zero_le_two hε))
  have hF : ‖F (y - A (Q y))‖ ≤ 2*ε*D := by
    change ‖(1-R) (Q (y - A (Q y)))‖ ≤ _
    exact (hit_contraction hR.one_sub.norm_le _).trans ((hit_contraction hQ.norm_le _).trans hTail)
  have hResidual : ‖(1-R) (Q y)‖ ≤ 4*ε*D := by
    have hSplit : (1-R) (Q y) = G y + F (y - A (Q y)) := by
      change F y = F (A (Q y)) + F (y - A (Q y))
      rw [map_sub]
      abel
    rw [hSplit]
    exact (norm_add_le _ _).trans ((add_le_add hG hF).trans_eq (by ring))
  let w := (R*Q) y
  have hNear : ‖z - w‖ ≤ 6*ε*D := by
    have hSplit : z - w = (z-y) + (y-Q y) + (1-R) (Q y) := by
      simp only [w, mul_apply_eq_comp, sub_apply, one_apply_eq_self]
      abel
    rw [hSplit]
    exact (norm_add_le _ _).trans
      ((add_le_add ((norm_add_le _ _).trans (add_le_add hz ht)) hResidual).trans_eq (by ring))
  have hDiff (v : completedHilbert.E) : ‖(1-H) v‖ ≤ 2*‖v‖ := by
    rw [sub_apply, one_apply_eq_self, two_mul]
    exact (norm_sub_le v (H v)).trans (add_le_add le_rfl (hit_contraction hH v))
  have transfer (K : Op completedHilbert) {b : ℝ} (hb : 1 ≤ b) (hK : ‖K‖ ≤ b)
      (hSmall : ‖(1-H) * (K * (R*Q))‖ ≤ ε) : ‖H (K z) - K z‖ ≤ 20*b*ε*D := by
    let L : Op completedHilbert := (1-H) * (K * (R*Q))
    have hRef : ‖(1-H) (K w)‖ ≤ ε*D :=
      (L.le_of_opNorm_le hSmall y).trans (mul_le_mul_of_nonneg_left hy hε)
    have hb₀ : 0 ≤ b := zero_le_one.trans hb
    have hErr : ‖(1-H) (K (z-w))‖ ≤ 12*b*ε*D :=
      (hDiff _).trans ((mul_le_mul_of_nonneg_left
        ((K.le_of_opNorm_le hK (z-w)).trans (mul_le_mul_of_nonneg_left hNear hb₀)) zero_le_two).trans_eq
          (by ring))
    have hSplit : (1-H) (K z) = (1-H) (K w) + (1-H) (K (z-w)) := by
      rw [map_sub K, map_sub (1-H)]
      abel
    rw [norm_sub_rev, ← show (1-H) (K z) = K z - H (K z) by rw [sub_apply, one_apply_eq_self], hSplit]
    refine (norm_add_le _ _).trans ((add_le_add hRef hErr).trans ?_)
    have hScale : ε*D ≤ b*ε*D := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hε) hD
    have hPos : 0 ≤ b*ε*D := mul_nonneg (mul_nonneg hb₀ hε) hD
    linarith only [hScale, hPos]
  have hTM : ‖T*M‖ ≤ B := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hM).trans hT)
  exact ⟨by simpa only [one_mul, mul_one] using transfer M le_rfl hM h₁,
    transfer (T*M) hB hTM (by simpa only [mul_assoc] using h₂)⟩

/-- A projection transported on the two partial rotations is a contraction. -/
theorem broad_hit_path_norm {c : Constants} (F : Bool → NewtonLocalGroup c)
    (i : Bool) (P : Op completedHilbert) (t : ℝ) (hP : IsStarProjection P) :
    ‖newtonHitPath F i P t‖ ≤ 1 := by
  let U := (F false).flow (if i then -1/c.hbar else 0)
  let W := (F i).flow t
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖W (U (P (U.symm (W.symm v))))‖ ≤ 1*‖v‖
  rw [W.norm_map, U.norm_map, one_mul]
  exact (hit_contraction hP.norm_le _).trans_eq (by rw [U.symm.norm_map, W.symm.norm_map])

/-- The transported defect is exactly the original projection defect. -/
theorem broad_hit_path_defect {c : Constants} (F : Bool → NewtonLocalGroup c)
    (i : Bool) (P : Op completedHilbert) (t : ℝ) (u : completedHilbert.E) :
    let y := (F i).flow t (if i then (F false).flow (-1/c.hbar) u else u)
    ‖y - newtonHitPath F i P t y‖ = ‖u - P u‖ := by
  intro y
  let U := (F false).flow (if i then -1/c.hbar else 0)
  let W := (F i).flow t
  have hy : y = W (U u) := by
    cases i
    · change (F false).flow t u = (F false).flow t ((F false).flow 0 u)
      rw [stone_zero (F false).stone]
    · rfl
  change ‖y - W (U (P (U.symm (W.symm y))))‖ = _
  rw [hy, W.symm_apply_apply, U.symm_apply_apply, ← W.map_sub, ← U.map_sub, W.norm_map, U.norm_map]

end QG.Scalar.Dynamics.Radiation
