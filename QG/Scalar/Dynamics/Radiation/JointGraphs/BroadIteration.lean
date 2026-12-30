import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadVariation

/-! Arbitrary Hilbert accuracy for the moving-frame evolution.
Each projected variation gains a half power on all joint columns. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition Fields QG.Spectral
open Einstein (JointColumn ForwardExpansion)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ} {t : ℝ}
    {U V : ℕ → ℝ → ℝ → Unitary H H}

variable {ξ γ : ℝ} {r s : ℕ → ℝ}

private theorem BroadVariation.step (h : BroadVariation E L t U V)
    (hE : E.nonnegative) (hL : Tendsto L atTop atTop) (hξ : 0 < ξ)
    (hγ : BroadProjected E L t U (fun n => E.P (Ioi (L n^ξ))) γ) :
    BroadProjected E L t U (fun n => E.P (Ioi (L n^ξ))) (γ-1/2) := by
  let P := fun n => E.P (Ioi (L n^ξ))
  have hP : ∀ n v, ‖P n v‖ ≤ ‖v‖ := fun _ => (fromSpectral E).contract measurableSet_Ioi
  intro r s hr hs v hv
  have hV := broad_tail_column hE hL (h.columns r s hr hs v hv) ξ (|γ|+1) hξ (by positivity)
  have hLarge := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp hL).eventually_ge_atTop
    (2*|t|+3)
  filter_upwards [h.projected hE hL hP hγ hr hs hv,hV,hLarge,hL.eventually_ge_atTop 1]
    with n hD hV hB hl
  have hl' := zero_lt_one.trans_le hl
  let y := V n (r n) (s n) (v n)
  let x := U n (r n) (s n) (v n)
  have hLead : ‖P n ((L n : ℂ) • y)‖ ≤ L n^γ := by
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hl'.le]
    refine (mul_le_mul_of_nonneg_left hV hl'.le).trans ?_
    nth_rw 1 [← Real.rpow_one (L n)]
    rw [← Real.rpow_add hl']
    exact Real.rpow_le_rpow_of_exponent_le hl (by linarith [neg_le_abs γ])
  apply le_of_mul_le_mul_left _ hl'
  calc
    L n * ‖P n x‖ = ‖P n ((L n : ℂ) • x)‖ := by
      rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hl'.le]
    _ ≤ ‖P n ((L n : ℂ) • y)‖ + ‖P n ((L n : ℂ) • (y-x))‖ := by
      rw [smul_sub,map_sub,norm_sub_rev,add_comm]
      exact norm_le_norm_sub_add _ _
    _ ≤ L n^γ + (2*|t|+2)*L n^γ := add_le_add hLead hD
    _ = (2*|t|+3)*L n^γ := by ring
    _ ≤ L n^(1/2:ℝ)*L n^γ := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hl'.le _)
    _ = L n * L n^(γ-1/2) := by
      rw [← Real.rpow_add hl',show (1/2:ℝ)+γ = 1+(γ-1/2) by ring,Real.rpow_add hl',Real.rpow_one]

/-- Rapid high tails of the exact orbit follow by induction on the
number of projected variations. Each input is a joint column. -/
theorem BroadVariation.tail (h : BroadVariation E L t U V)
    (hE : E.nonnegative) (hL : Tendsto L atTop atTop) (hξ : 0 < ξ)
    (γ : ℝ) : BroadProjected E L t U (fun n => E.P (Ioi (L n^ξ))) γ := by
  have bound (k : ℕ) :
      BroadProjected E L t U (fun n => E.P (Ioi (L n^ξ))) (1-(k:ℝ)/2) := by
    induction k with
    | zero =>
      exact broad_projected_start hL (fun _ => (fromSpectral E).contract measurableSet_Ioi)
        (by norm_num)
    | succ k ih =>
      rw [Nat.cast_succ,show 1-((k:ℝ)+1)/2 = 1-(k:ℝ)/2-1/2 by ring]
      exact h.step hE hL hξ ih
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(1-γ))
  intro r s hr hs v hv
  filter_upwards [bound k r s hr hs v hv,hL.eventually_ge_atTop 1] with n hK hl
  exact hK.trans (Real.rpow_le_rpow_of_exponent_le hl (by linarith only [hk]))

/-- A single correction works at every requested precision. The leading
motion and the exact motion are fixed before the choice of dates. -/
theorem BroadVariation.correction (h : BroadVariation E L t U V)
    (hE : E.nonnegative) (hL : Tendsto L atTop atTop)
    (hr : ∀ n, r n ∈ uIcc 0 t) (hs : ∀ n, s n ∈ uIcc 0 t)
    {v : ℕ → H.E} (hv : JointColumn E L v) :
    let z (n : ℕ) := (L n : ℂ) • (V n (r n) (s n) (v n) - U n (r n) (s n) (v n))
    ∃ u, JointColumn E L u ∧ ∀ p > (0:ℝ), ∀ᶠ n in atTop, ‖z n - u n‖ ≤ L n^(-p) := by
  intro z
  apply broad_tail_expand hE hL
  · intro η hη
    have h₁ : ∀ (_ : ℕ) v, ‖(1 : Op H) v‖ ≤ ‖v‖ := fun _ _ => le_rfl
    have hPrice := h.projected hE hL h₁ (broad_projected_start hL h₁ (half_pos hη)) hr hs hv
    filter_upwards [hPrice,hL.eventually_gt_atTop 0,
      ((tendsto_rpow_atTop (half_pos hη)).comp hL).eventually_ge_atTop (2*|t|+2)]
      with n hP hl hK
    exact hP.trans ((mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hl.le _)).trans_eq
      (by rw [Function.comp_apply,← Real.rpow_add hl,add_halves]))
  · intro ξ hξ p _
    have hP : ∀ n v, ‖E.P (Ioi (L n^ξ)) v‖ ≤ ‖v‖ :=
      fun _ => (fromSpectral E).contract measurableSet_Ioi
    have hPrice := h.projected hE hL hP (h.tail hE hL hξ (-p-1)) hr hs hv
    filter_upwards [hPrice,hL.eventually_gt_atTop 0,hL.eventually_ge_atTop (2*|t|+2)]
      with n hZ hl hK
    refine hZ.trans ((mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hl.le _)).trans_eq ?_)
    nth_rw 1 [← Real.rpow_one (L n)]
    rw [← Real.rpow_add hl,show 1+(-p-1) = -p by ring]

theorem BroadVariation.expansion (h : BroadVariation E L t U V)
    (hE : E.nonnegative) (hL : Tendsto L atTop atTop)
    (hr : ∀ n, r n ∈ uIcc 0 t) (hs : ∀ n, s n ∈ uIcc 0 t) :
    ForwardExpansion E L (fun n => U n (r n) (s n)) (fun n => V n (r n) (s n)) := by
  intro v hv p hp
  obtain ⟨u,hu,hErr⟩ := h.correction hE hL hr hs hv
  refine ⟨u,hu,?_⟩
  filter_upwards [hErr p hp,hL.eventually_ge_atTop 1] with n he hl
  have hl' := zero_lt_one.trans_le hl
  let y := V n (r n) (s n) (v n)
  let x := U n (r n) (s n) (v n)
  have hCancel : x - (y - (L n : ℂ)⁻¹ • u n) =
      -((L n : ℂ)⁻¹ • ((L n : ℂ) • (y-x) - u n)) := by
    rw [smul_sub _ ((L n : ℂ) • _), inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hl'.ne')]
    abel
  rw [hCancel, norm_neg, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hl'.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hl)).trans he

end QG.Scalar.Dynamics.Radiation
