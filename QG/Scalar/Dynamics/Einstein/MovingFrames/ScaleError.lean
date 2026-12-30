import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleTransport

/-! Homogeneity of the scaled graph prices and the resulting paired clock transport. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge bound_smul)

set_option autoImplicit false

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
  {p q : ℕ → ℝ} {u v : ℕ → H.E} {U V : ℕ → Unitary H H}

/-- Divide by the column's price, using the total inverse at every index. -/
theorem ScaleColumn.normalize (h : ScaleColumn E s p u) :
    ScaleColumn E s 1 (fun n => (p n : ℂ)⁻¹ • u n) := by
  refine ⟨.of_forall (fun _ => zero_le_one), ?_⟩
  intro m ε hε
  obtain ⟨C, hC, hb⟩ := h.2 m ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [h.1, hb, s.range] with n hp hn hr j hj
  have hInv : (p n)⁻¹ * p n ≤ 1 := by
    rcases hp.eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [inv_mul_cancel₀ hpos.ne']
  have hR : 0 ≤ s.R n := zero_le_one.trans hr.1
  have hL : 0 ≤ s.L n := hR.trans hr.2
  have hFactor : 0 ≤ (s.R n)^j * (C * (s.L n)^ε) := by positivity
  refine bound_enlarge (bound_smul ((p n : ℂ)⁻¹) (hn j hj)) ?_
  change ‖(p n : ℂ)⁻¹‖ * ((s.R n)^j * (C * (s.L n)^ε * p n)) ≤
    (s.R n)^j * (C * (s.L n)^ε * 1)
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, mul_one]
  calc
    _ = ((s.R n)^j * (C * (s.L n)^ε)) * ((p n)⁻¹ * p n) := by ring
    _ ≤ _ := mul_le_of_le_one_right hFactor hInv

/-- Multiply a column by a nonnegative price, multiplying the graph prices pointwise. -/
theorem ScaleColumn.recover (h : ScaleColumn E s q u) (hp : ∀ᶠ n in atTop, 0 ≤ p n) :
    ScaleColumn E s (p * q) (fun n => (p n : ℂ) • u n) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hp, h.1] with n hpn hqn
    exact mul_nonneg hpn hqn
  · intro m ε hε
    obtain ⟨C, hC, hb⟩ := h.2 m ε hε
    refine ⟨C, hC, ?_⟩
    filter_upwards [hp, hb] with n hpn hn j hj
    refine bound_enlarge (bound_smul (p n : ℂ) (hn j hj)) ?_
    change ‖(p n : ℂ)‖ * ((s.R n)^j * (C * (s.L n)^ε * q n)) ≤
      (s.R n)^j * (C * (s.L n)^ε * (p n * q n))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpn]
    exact le_of_eq (by ring)

/-- The ideal clock preserves unit-price columns, and the clock difference
has the comparison price on those same columns. -/
def ScaleClockError (E : Spectrum H) (s : ResponseScale) (U V : ℕ → Unitary H H) : Prop :=
  ∀ u, ScaleColumn E s 1 u →
    ScaleColumn E s 1 (fun n => V n (u n)) ∧
      ScaleColumn E s s.clock (fun n => U n (u n) - V n (u n))

private theorem ScaleClockError.at_price (h : ScaleClockError E s U V)
    (hu : ScaleColumn E s p u) :
    ScaleColumn E s p (fun n => V n (u n)) ∧
      ScaleColumn E s (s.clock * p) (fun n => U n (u n) - V n (u n)) := by
  let z (n : ℕ) := (p n : ℂ)⁻¹ • u n
  obtain ⟨hV, hGap⟩ := h z hu.normalize
  have he : (fun n => (p n : ℂ) • z n) =ᶠ[atTop] u := by
    filter_upwards [hu.norm (zero_lt_one : (0 : ℝ) < 1)] with n hn
    by_cases h0 : p n = 0
    · have hu0 : u n = 0 := norm_le_zero_iff.mp (by simpa only [h0, mul_zero] using hn)
      simp only [h0, Complex.ofReal_zero, zero_smul, hu0]
    · simp only [z, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0), one_smul]
  have hIdeal : ScaleColumn E s (p * 1) (fun n => V n (u n)) :=
    (hV.recover hu.1).congr (he.mono fun n hn =>
      (map_smul (V n) (p n : ℂ) (z n)).symm.trans (congrArg (V n) hn))
  have hDiff : ScaleColumn E s (p * s.clock) (fun n => U n (u n) - V n (u n)) :=
    (hGap.recover hu.1).congr (he.mono fun n hn => by
      dsimp only at hn ⊢
      rw [smul_sub, ← map_smul, ← map_smul, hn])
  exact ⟨by simpa only [mul_one] using hIdeal, by simpa only [mul_comm p s.clock] using hDiff⟩

private theorem response_clock_le_one (s : ResponseScale) : ∀ᶠ n in atTop, s.clock n ≤ 1 := by
  filter_upwards [s.band, s.large.eventually_gt_atTop (0 : ℝ)] with n hr hL
  apply (div_le_one (sq_pos_of_pos hL)).mpr
  calc
    (s.R n)^3 ≤ ((s.L n)^(2/3 : ℝ))^3 := pow_le_pow_left₀ (zero_le_one.trans hr.1) hr.2 3
    _ = (s.L n)^2 := by
      rw [← Real.rpow_mul_natCast hL.le,
        show (2/3 : ℝ) * (↑(3 : ℕ) : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem ScaleClockError.transportPair (h : ScaleClockError E s U V)
    (hPair : ScalePair E s p u v) :
    ScalePair E s p (fun n => U n (u n)) (fun n => V n (v n)) := by
  have hv := (h.at_price hPair.ideal).1
  have hw := (h.at_price hPair.gap).1
  have hu := (h.at_price hPair.actual).2
  have hGap : ScaleColumn E s (s.clock * p) (fun n => U n (u n) - V n (v n)) := by
    apply (hu.add hw).congr (.of_forall fun n => ?_)
    dsimp only
    rw [map_sub]
    abel
  have hp : s.clock * p ≤ᶠ[atTop] p := by
    filter_upwards [response_clock_le_one s, hPair.actual.1] with n hc hpn
    exact mul_le_of_le_one_left hpn hc
  refine ⟨((hGap.mono hp).add hv).congr (.of_forall fun n => ?_), hv, hGap⟩
  exact sub_add_cancel (U n (u n)) (V n (v n))

/-- Unit-price clock estimates in both orientations give the paired transport
on every admissible price, including columns of vanishing price. -/
theorem ScaleTransport.of_clock (h : ScaleClockError E s U V)
    (hInv : ScaleClockError E s (fun n => (U n).symm) (fun n => (V n).symm)) :
    ScaleTransport E s U V :=
  ⟨fun hp => h.transportPair hp, fun hp => hInv.transportPair hp⟩

end QG.Scalar.Fields
