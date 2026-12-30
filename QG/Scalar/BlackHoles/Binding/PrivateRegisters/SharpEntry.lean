import QG.Canonical.BlackHoles.ClockChart
import QG.Scalar.BlackHoles.Records.Histories.Mesh

/-! Reserve and entry mass bounds on the actual canonical live settings. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (length₂ spacing reserve)
open QG.Canonical.BH.IdleLaw (Live Table stopped)

namespace QG.Scalar.Binding.SharpEntry

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- The actual spacing has a strictly positive denominator when the
setting mass is greater than one. -/
theorem spacing_pos_of_mass_gt_one {s : IdleLaw.Setting} (hm : 1 < s.2.1) :
    0 < spacing s := by
  unfold spacing length₂
  exact div_pos (mul_pos (by norm_num) Real.pi_pos)
    (mul_pos (zero_lt_one.trans hm) (pow_pos (Real.log_pos hm) _))

/-- From dyad five onwards the whole packed reserve fits below (5r_j),
and every level up to the actual opening level has mass at most the
setting mass. -/
theorem bounds_of_dyad_ge_five (T : Table B) {j : ℕ} (hj : 5 ≤ j)
    (s : Live B) (hs : s.val.1 = j) :
    2 * reserve s.val ≤ 5 * r j ∧
      ∀ a ≤ (T.atKey s).initial, IdleLaw.mass s.val a ≤ s.val.2.1 := by
  have hr : 32 ≤ r j := by
    unfold r
    simpa only [show (2 : ℝ) ^ (5 : ℕ) = 32 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
  have hmass : 10 ≤ s.val.2.1 := by
    have hlo : (0.45 : ℝ) * r s.val.1 ≤ s.val.2.1 := s.property.2.1.1
    rw [hs] at hlo
    linarith only [hlo, hr]
  have hmassUpper : s.val.2.1 ≤ (2.1 : ℝ) * r j := by
    rw [← hs]
    exact s.property.2.1.2
  have hM : 0 < s.val.2.1 := by linarith only [hmass]
  have hlog : 1 ≤ Real.log s.val.2.1 :=
    (Real.le_log_iff_exp_le hM).2 (by linarith only [Real.exp_one_lt_d9, hmass])
  have hsqrtLower : 1 ≤ Real.sqrt (Real.log s.val.2.1) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlog
  have hsqrtPos : 0 < Real.sqrt (Real.log s.val.2.1) := zero_lt_one.trans_le hsqrtLower
  have hreserveUpper : reserve s.val ≤ s.val.2.1 := by
    unfold reserve
    exact div_le_self hM.le hsqrtLower
  refine ⟨by linarith only [hreserveUpper, hmassUpper, hr], ?_⟩
  have hspace : 0 < spacing s.val := spacing_pos_of_mass_gt_one (by linarith only [hmass])
  have hlength : 1 ≤ length₂ s.val := by
    simpa only [length₂, one_pow] using pow_le_pow_left₀ zero_le_one hlog 2
  have hden : 10 ≤ s.val.2.1 * length₂ s.val := by
    exact hmass.trans (le_mul_of_one_le_right hM.le hlength)
  have hspaceUpper : spacing s.val ≤ 1 :=
    (div_le_one (by linarith only [hden])).2 (by linarith only [hden, Real.pi_lt_four])
  have hsqrtUpper : Real.sqrt (Real.log s.val.2.1) ≤ s.val.2.1 := by
    refine Real.sqrt_le_iff.mpr ⟨hM.le, ?_⟩
    have h := mul_nonneg hM.le (show 0 ≤ s.val.2.1 - 1 by linarith only [hmass])
    nlinarith only [h, Real.log_le_sub_one_of_pos hM]
  have hreserveLower : 1 ≤ reserve s.val := by
    unfold reserve
    exact (le_div_iff₀ hsqrtPos).2 (by simpa only [one_mul] using hsqrtUpper)
  have hstopped : 0 ≤ stopped B s.val := s.property.2.2.2.1.1
  have hpartner : 0 < (T.atKey s).d.partner := (T.atKey s).d.allowed.2.2.2.2.2.2.2.2.1
  let remaining := s.val.2.1 - stopped B s.val - (T.atKey s).d.partner - reserve s.val
  have hentry : (T.atKey s).initial = Driven.nearest (remaining / spacing s.val) :=
    (T.atKey s).starting
  have hinitial : IdleLaw.mass s.val (T.atKey s).initial ≤ s.val.2.1 := by
    by_cases hnum : 0 ≤ remaining
    · have hround := (abs_le.mp (QG.Scalar.Records.nearest _ (div_nonneg hnum hspace.le))).2
      have hcast : (Driven.nearest (remaining / spacing s.val) : ℝ) ≤
          remaining / spacing s.val + 1 / 2 := by linarith only [hround]
      have hmul := mul_le_mul_of_nonneg_right hcast hspace.le
      rw [add_mul, div_mul_cancel₀ _ hspace.ne'] at hmul
      rw [IdleLaw.mass, hentry]
      dsimp only [remaining] at hmul
      linarith only [hmul, hspaceUpper, hreserveLower, hstopped, hpartner]
    · have hz : (T.atKey s).initial = 0 := by
        rw [hentry, Driven.nearest]
        exact Nat.ceil_eq_zero.mpr (by
          linarith only [div_neg_of_neg_of_pos (lt_of_not_ge hnum) hspace])
      simpa only [IdleLaw.mass, hz, Nat.cast_zero, zero_mul] using hM.le
  intro a ha
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hspace.le).trans hinitial

/-- One dyad floor works uniformly for all live settings and all their
levels up to the initial level. -/
theorem eventually_bounds (T : Table B) :
    ∀ᶠ j : ℕ in atTop, ∀ s : Live B, s.val.1 = j →
      2 * reserve s.val ≤ 5 * r j ∧
      ∀ a ≤ (T.atKey s).initial, IdleLaw.mass s.val a ≤ s.val.2.1 := by
  filter_upwards [eventually_ge_atTop (5 : ℕ)] with j hj s hs
  exact bounds_of_dyad_ge_five T hj s hs

end QG.Scalar.Binding.SharpEntry
