import QG.Cutoffs.ChargeOrder

/-! Accumulate the second list of charges at fixed counts. At a completed endpoint the
unspent error is sufficient to pay for the next partial block and one final wall. -/

noncomputable section
namespace QG.Cutoffs
open ScalarModel QG.Approximation Oscillator

theorem largerTest {i j : ℕ} (h : i ≤ j) : CoversTest (largeTest j) (largeTest i) := by
  have hi : (i : ℝ) ≤ j := Nat.cast_le.mpr h
  refine ⟨h,h,?_,hi⟩
  change (max 1 (j:ℝ))⁻¹ ≤ (max 1 (i:ℝ))⁻¹
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (max_le_max le_rfl hi)

variable {H : Hilbert} {g s : ℕ} {hbar ε : ℝ} {hh : 0 < hbar}
    {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {x y : Outcome H} {u : WordTest}

-- Charge is reflexive only after proving the relevant product domains.
theorem zeroRightCharge (h : Charge hh U u x y ε) : Charge hh U u y y 0 := by
  refine ⟨by simp,le_rfl,?_,?_⟩
  · intro B p hp hr
    obtain ⟨_,w,_,hw,_⟩ := h.products.ground B p hp hr
    exact ⟨w,w,hw,hw,by rw [sub_self]; exact InPower.zero _ _ le_rfl⟩
  intro B p hp hr v
  obtain ⟨_,w,_,hw,_⟩ := h.products.regular B p hp hr v
  exact ⟨w,w,hw,hw,by rw [sub_self,zero_mul]; exact InPower.zero _ _ le_rfl⟩

theorem indexBelowDegree (q : Degrees) (i : ℕ) : i < q.J i := by
  induction i with
  | zero => exact lt_of_lt_of_le (by decide) q.first
  | succ i ih => exact lt_of_le_of_lt ih (q.increasing (Nat.lt_succ_self i))

theorem dyadicHalf (j : ℕ) : dyadic (j+1) = dyadic j / 2 := by
  rw [dyadic,dyadic,pow_succ,mul_one_div]

variable {c : Constants} {L : Bands} {P : WeightedAxes} {t : Counts → Demand} {m : ℕ → ℕ}
    (b : TestedSeries c P L t m) {a : Site} {i j : ℕ}
    (ha : (counts a).index ≤ i) (hb : InBox a (i+1))

include ha hb in
theorem endpointCost (hj : i ≤ j) :
    Charge c.quantum (coordinates (a.g+a.s)) (largeTest (i+1))
      (outcome (b.bare a (b.degrees.J j))) (outcome (b.bare a (b.degrees.J i)))
      (dyadic (i+1) - dyadic (j+1)) := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact zeroRightCharge (b.step_charge ha hb
      (b.degrees.increasing (Nat.lt_succ_self _)) le_rfl (b.degrees.even _)).2
  | succ j hj ih =>
    have h := (b.step_charge (ha.trans hj) (hb.mono (Nat.succ_le_succ hj))
      (b.degrees.increasing (Nat.lt_succ_self _)) le_rfl (b.degrees.even _)).2
    have hl := chargeRestrict h (largerTest (Nat.succ_le_succ hj)) le_rfl
    apply (hl.trans ih).mono
    rw [dyadicHalf (j+1)]
    linarith

end QG.Cutoffs
