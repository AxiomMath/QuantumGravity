import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleMotion
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleProduct

/-! Motion prices for a conjugated placement defect. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- Two differentiated frame factors cost at most two factors of the scale.
A constant defect with two inverse powers therefore leaves the annular
price for each variation of the full conjugated motion. -/
theorem scale_motion_of_conjugation {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {A B : ℕ → ℝ → Op H} (hA : ScaleJet E s (s.L * s.R) 1 1 A A)
    (hB : ScaleJet E s (s.L * s.R) 1 1 B B) {U : ℕ → Op H}
    (hU : ∀ {p u}, ScaleColumn E s p u →
      ScaleColumn E s ((s.L * s.L)⁻¹ * p) (fun n => U n (u n))) :
    ScaleMotion E s (fun n t => 1 + A n t * U n * B n t) := by
  let k := s.L * s.R
  let q := (s.L * s.L)⁻¹
  let D (n : ℕ) (t : ℝ) := A n t * U n * B n t
  have hq : ∀ᶠ n in atTop, 0 ≤ q n :=
    .of_forall fun n => inv_nonneg.mpr (mul_self_nonneg (s.L n))
  have hConst : ScaleJet E s k q q (fun n _ => U n) (fun n _ => U n) := by
    apply ScaleJet.constant hA.rate hq
    intro p u v hp
    refine ⟨hU hp.actual, hU hp.ideal, ?_⟩
    rw [mul_left_comm s.clock q]
    simpa only [map_sub] using hU hp.gap
  have hDefect : ScaleJet E s k q q D D := by
    simpa only [one_mul, mul_one, D, k] using (hA.product hConst).product hB
  refine ⟨hDefect.strong.mono (fun n hn => ?_), ?_⟩
  · intro F v hF
    simpa only [add_apply, one_apply_eq_self, D] using hF.add (hn.1 hF)
  intro p u hu
  obtain ⟨d, _, y, _, hValue, hFirst, hSecond, hExpand⟩ := hDefect.expand (ScalePair.same hu)
  have hPrices : ∀ᶠ n in atTop, (q * p) n ≤ p n ∧ (k * (q * p)) n ≤ (s.R * p) n ∧
      (k * (k * (q * p))) n ≤ (s.R * (s.R * p)) n := by
    filter_upwards [s.range, hu.1] with n hn hpn
    have hL : 1 ≤ s.L n := hn.1.trans hn.2
    have hL₀ := (zero_lt_one.trans_le hL).ne'
    change (s.L n * s.L n)⁻¹ * p n ≤ p n ∧
      (s.L n * s.R n) * ((s.L n * s.L n)⁻¹ * p n) ≤ s.R n * p n ∧
      (s.L n * s.R n) * ((s.L n * s.R n) * ((s.L n * s.L n)⁻¹ * p n)) ≤
        s.R n * (s.R n * p n)
    refine ⟨mul_le_of_le_one_left hpn (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hL hL)),
      ?_, ?_⟩
    · have hCancel : s.L n * (s.L n * s.L n)⁻¹ = (s.L n)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hL₀, one_mul]
      calc
        _ = (s.L n * (s.L n * s.L n)⁻¹) * (s.R n * p n) := by ring
        _ ≤ _ := by
          rw [hCancel]
          exact mul_le_of_le_one_left (mul_nonneg (zero_le_one.trans hn.1) hpn)
            (inv_le_one_of_one_le₀ hL)
    · apply le_of_eq
      calc
        _ = ((s.L n * s.L n) * (s.L n * s.L n)⁻¹) * (s.R n * (s.R n * p n)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (mul_ne_zero hL₀ hL₀), one_mul]
  refine ⟨d, y, ?_, hFirst.actual.mono (hPrices.mono fun _ hn => hn.2.1),
    hSecond.actual.mono (hPrices.mono fun _ hn => hn.2.2), ?_⟩
  · simpa only [add_apply, one_apply_eq_self, D] using
      hu.add (hValue.actual.mono (hPrices.mono fun _ hn => hn.1))
  · refine hExpand.mono fun n hn => ?_
    simpa only [add_apply, one_apply_eq_self, zero_add, D] using
      (ResponseExpansion.const (u n)).add hn.1

end QG.Scalar.Fields
