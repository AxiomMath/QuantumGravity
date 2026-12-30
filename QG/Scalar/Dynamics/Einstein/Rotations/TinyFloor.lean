import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
import QG.Scalar.Fields.Energy.Contact.RelativeEntrySmallStrength

/-! Agreement below a physical energy floor suppresses a comoving graph difference. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered

set_option autoImplicit false

/-- Two physical actions agreeing below a positive energy floor have a
comoving difference of arbitrary inverse polynomial order when the input
has sufficiently many shifted energy powers. -/
theorem tiny_floor_difference {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (U V : Unitary x.H x.H)
    (hU : GraphControl x.F.energy U) (hV : GraphControl x.F.energy V)
    {B : ℝ} (hb : 0 < B) (hFix : ∀ v, x.F.energy.P (Iic B) v = v → U v = V v)
    (m a : ℕ) : ∃ k : ℕ, ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      Graph (x.F.energy.power k) v z →
      let R := x.F.scaling L
      x.F.energy.graphBound m (R.symm (U (R v) - V (R v))) (C/L^a * ‖z‖) := by
  let E := x.F.energy
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  obtain ⟨qU, CU, _, hCU, hApplyU⟩ := hU (m : ℝ) (Nat.cast_nonneg m)
  obtain ⟨qV, CV, _, hCV, hApplyV⟩ := hV (m : ℝ) (Nat.cast_nonneg m)
  let q := max ⌈qU⌉₊ ⌈qV⌉₊
  let d := m+a
  have hqU : qU ≤ (q : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
  have hqV : qV ≤ (q : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨q+d, (CU+CV)/B^d, by positivity, ?_⟩
  intro L hL v z hz R
  have hL₀ := zero_lt_one.trans_le hL
  have hScaling : (S.fock c.hbar).scaling L = S.scaling L := rfl
  let v₀ := E.P (Iic B) (R v)
  let v₁ := E.P (Ioi B) (R v)
  have hSplit : v₀ + v₁ = R v := rareReturn_spectral_compl E B (R v)
  have hv₀ : E.P (Iic B) v₀ = v₀ := by
    change (E.P (Iic B) * E.P (Iic B)) (R v) = E.P (Iic B) (R v)
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hErr : U (R v) - V (R v) = U v₁ - V v₁ := by
    conv_lhs => rw [← hSplit, map_add, map_add, hFix v₀ hv₀]
    abel
  have hLow : R (E.P (Iic (L*B)) v) = v₀ := by
    have h := rareReturn_reached_comoving_cap S hF hL₀ (L*B) (R v)
    change R (E.P (Iic (L*B)) (R.symm (R v))) = E.P (Iic ((L*B)/L)) (R v) at h
    rw [LinearIsometryEquiv.symm_apply_apply, mul_div_cancel_left₀ B hL₀.ne'] at h
    exact h
  have hHigh : R (E.P (Ioi (L*B)) v) = v₁ := by
    have h := congrArg R (rareReturn_spectral_compl E (L*B) v)
    rw [map_add, hLow] at h
    exact add_left_cancel (h.trans hSplit.symm)
  obtain ⟨y, hy, hyN⟩ := relativeEntry_incident_tail E (mul_nonneg hL₀.le hb.le)
    (Nat.cast_le.mpr (Nat.le_add_right q d)) hz
  rw [show (q : ℝ) - ((q+d : ℕ) : ℝ) = -(d : ℝ) by push_cast; ring] at hyN
  have hPhysical : E.graphBound q v₁ ‖y‖ := by
    rw [← hHigh]
    change x.F.energy.graphBound q (x.F.scaling L (x.F.energy.P (Ioi (L*B)) v)) ‖y‖
    change Graph (x.F.energy.power q) (x.F.energy.P (Ioi (L*B)) v) y at hy
    rw [hF] at hy ⊢
    rw [hScaling]
    simpa only [max_eq_left (inv_le_one_of_one_le₀ hL), Real.one_rpow, one_mul] using
      sharpReturn_scaling_power c S hL₀ (Nat.cast_nonneg q) hy
  obtain ⟨p, hp, hpN⟩ := hPhysical
  obtain ⟨yU, hyU, hyUN⟩ := powerMono hE hqU hp
  obtain ⟨yV, hyV, hyVN⟩ := powerMono hE hqV hp
  obtain ⟨s, hs, hsN⟩ := closing_apply_graphControl hApplyU hyU
  obtain ⟨t, ht, htN⟩ := closing_apply_graphControl hApplyV hyV
  have hOut : Graph (x.F.energy.power m) (U (R v) - V (R v)) (s-t) := hErr ▸ graphSub hs ht
  have hNorm : ‖s-t‖ ≤ (CU+CV) * ‖y‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add (hsN.trans (mul_le_mul_of_nonneg_left (hyUN.trans hpN) hCU.le))
      (htN.trans (mul_le_mul_of_nonneg_left (hyVN.trans hpN) hCV.le))
  have hRestore : x.F.energy.graphBound m (R.symm (U (R v) - V (R v))) (L^m * ‖s-t‖) := by
    change x.F.energy.graphBound m ((x.F.scaling L).symm (U (x.F.scaling L v) - V (x.F.scaling L v))) _
    change Graph (x.F.energy.power m) (U (x.F.scaling L v) - V (x.F.scaling L v)) (s-t) at hOut
    rw [hF, hScaling] at hOut ⊢
    simpa only [max_eq_right hL, Real.rpow_natCast] using
      sharpReturn_inverseScaling_power c S hL₀ (Nat.cast_nonneg m) hOut
  obtain ⟨u, hu, huN⟩ := hRestore
  refine ⟨u, hu, huN.trans ?_⟩
  have hGain : L^m * (1+L*B)^(-(d : ℝ)) ≤ (1/B^d)/L^a := by
    calc
      _ ≤ L^m * (L*B)^(-(d : ℝ)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (mul_pos hL₀ hb) (le_add_of_nonneg_left zero_le_one)
          (neg_nonpos.mpr (Nat.cast_nonneg d))) (by positivity)
      _ = _ := by
        rw [Real.rpow_neg (mul_nonneg hL₀.le hb.le), Real.rpow_natCast, mul_pow]
        dsimp only [d]
        rw [pow_add L]
        field_simp [hL₀.ne', hb.ne']
  calc
    _ ≤ L^m * ((CU+CV) * ((1+L*B)^(-(d : ℝ)) * ‖z‖)) :=
      mul_le_mul_of_nonneg_left (hNorm.trans (mul_le_mul_of_nonneg_left hyN (by positivity)))
        (by positivity)
    _ = (CU+CV) * (L^m * (1+L*B)^(-(d : ℝ))) * ‖z‖ := by ring
    _ ≤ (CU+CV) * ((1/B^d)/L^a) * ‖z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGain (by positivity)) (norm_nonneg _)
    _ = _ := by ring

end QG.Scalar.Dynamics.Einstein
