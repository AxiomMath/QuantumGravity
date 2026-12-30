import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRestoredGraphs
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
import QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn

/-! Restore the actual low-fixing final placement in the low-dyad norm estimate. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail
open private reached_wait_tail_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn
open private outgoing_restored_dyad from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingLowDyad

variable {c : Constants} {x : Realized c}

/-- The final laboratory identification in the original comoving frame. -/
def rareReturnOutgoingPlacement (A : Unitary x.H x.H) (L : ℝ) : Unitary x.H x.H :=
  ((x.F.scaling L).trans A).trans (x.F.scaling L).symm

private theorem outgoing_placement_norm (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (A : Unitary x.H x.H) {D L : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hFix : ∀ v, boundedEnergy x D v → A v = v) {v z : x.H.E}
    (hz : Graph (x.F.energy.power 2) v z) :
    ‖rareReturnOutgoingPlacement A L v - v‖ ≤ 2 * (L*D)^(-(2 : ℝ)) * ‖z‖ := by
  let E := x.F.energy
  let P := E.P (Iic (L*D))
  let Q := E.P (Ioi (L*D))
  let A' := rareReturnOutgoingPlacement A L
  have hLow : A' (P v) = P v := by
    let V := x.F.scaling L
    have hEq : V (P v) = E.P (Iic D) (V v) := by
      have h := rareReturn_reached_comoving_cap S hF hL (L*D) (V v)
      rw [V.symm_apply_apply, mul_div_cancel_left₀ D hL.ne'] at h
      exact h
    have hCap : boundedEnergy x D (V (P v)) := by
      change E.P (Iic D) (V (P v)) = V (P v)
      rw [hEq, show E.P (Iic D) (E.P (Iic D) (V v)) =
        (E.P (Iic D) * E.P (Iic D)) (V v) from rfl,
        ← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    change V.symm (A (V (P v))) = P v
    rw [hFix _ hCap, V.symm_apply_apply]
  have hSplit : P v + Q v = v := rareReturn_spectral_compl E _ _
  have hEq : A' v-v = A' (Q v)-Q v := by
    conv_lhs => rw [← hSplit, map_add, hLow]
    abel
  obtain ⟨y, hy, hyN⟩ := reached_wait_tail_power E (freeOrbit x.F c.quantum).positive
    (mul_nonneg hL.le hD.le) (q := 0) (d := 2) (by norm_num) (by simpa only [zero_add] using hz)
  rw [← (powerZero E _ _).mp hy] at hyN
  calc
    _ = ‖A' (Q v)-Q v‖ := congrArg norm hEq
    _ ≤ ‖A' (Q v)‖ + ‖Q v‖ := norm_sub_le _ _
    _ = 2 * ‖Q v‖ := by rw [LinearIsometryEquiv.norm_map, two_mul]
    _ ≤ 2 * ((1+L*D)^(-(2 : ℝ)) * ‖z‖) := mul_le_mul_of_nonneg_left hyN (by norm_num)
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (mul_pos hL hD)
        (le_add_of_nonneg_left zero_le_one) (by norm_num : -(2 : ℝ) ≤ 0)) (norm_nonneg _)

/-- A fixed laboratory energy floor allows restoration of the original
final placement at cost `C L⁻² R² ‖v‖` in norm. Only two powers of the
restored free comparison are used for the placement error. -/
theorem rareReturn_outgoing_uniform_ball_of_low_placement (w : Field x) (d : History)
    (L b γ : ℕ → ℝ) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (g : ℕ → Amp)
    (hL : Tendsto L atTop atTop) (A : ℕ → Unitary x.H x.H)
    {D : ℝ} (hD : 0 < D)
    (hFix : ∀ᶠ n in atTop, ∀ v, boundedEnergy x D v → A n v = v)
    {C : ℝ} (hC : 0 ≤ C)
    (hRestored : ∀ᶠ n in atTop, ∀ v z : x.H.E, Graph (x.F.energy.power 2) v z →
      x.F.energy.graphBound 2 (rareReturnOutgoingRestored d S g n v) (C * ‖z‖))
    {G : ℕ → ℝ} (hG : subpower atTop L G 0)
    (hBefore : ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      ‖(S.displacement (g n)).symm ((rareReturnOutgoingPlacement (A n) (L n)).symm
        (rareReturnOutgoingActual w d L b γ n v)) - x.F.free (duration d) v‖ ≤
        |G n| * (|b n| * (2 : ℝ)^j + (L n)^(-(2 : ℝ))*((2 : ℝ)^j)^3) * ‖v‖) :
    ∃ G' : ℕ → ℝ, subpower atTop L G' 0 ∧
      ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
        rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
        ‖(S.displacement (g n)).symm (rareReturnOutgoingActual w d L b γ n v) -
          x.F.free (duration d) v‖ ≤
          |G' n| * (|b n| * (2 : ℝ)^j + (L n)^(-(2 : ℝ))*((2 : ℝ)^j)^3) * ‖v‖ := by
  let K := 2 * D^(-(2 : ℝ)) * (C * (2 : ℝ)^(2 : ℝ))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKSub : subpower atTop L (fun _ => K) 0 := by
    intro ε hε
    simpa only [abs_of_nonneg hK, zero_add, Function.comp_apply] using ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop K
  refine ⟨fun n => |G n|+|K|, subpower_zero_add hL hG hKSub, ?_⟩
  filter_upwards [hFix, hRestored, hBefore, hL.eventually (eventually_ge_atTop 1)]
    with n hFix hRestored hBefore hLn
  intro j hj v hv
  let R : ℝ := (2 : ℝ)^j
  let a := rareReturnOutgoingRestored d S g n v
  let u := rareReturnOutgoingActual w d L b γ n v
  let P := rareReturnOutgoingPlacement (A n) (L n)
  let W := S.displacement (g n)
  have ha : a = W (x.F.free (duration d) v) := rfl
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hLp : 0 < L n := zero_lt_one.trans_le hLn
  obtain ⟨z, hz, hzN⟩ := outgoing_restored_dyad d S g hR
    (show 0 ≤ (2 : ℝ) by norm_num) hC hRestored hv
  have hPlace : ‖P a - a‖ ≤ K * ((L n)^(-(2 : ℝ))*R^3) * ‖v‖ := by
    refine (outgoing_placement_norm S hF (A n) hD hLp hFix hz).trans ?_
    calc
      _ ≤ 2*(L n * D)^(-(2 : ℝ))*((C*(2 : ℝ)^(2 : ℝ))*R^(2 : ℝ)*‖v‖) :=
        mul_le_mul_of_nonneg_left hzN (by positivity)
      _ = K * ((L n)^(-(2 : ℝ))*R^2) * ‖v‖ := by
        rw [Real.mul_rpow hLp.le hD.le]
        simp only [Real.rpow_two, K]
        ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (show (2 : ℕ) ≤ 3 by decide))
            (by positivity)) hK) (norm_nonneg _)
  have hPart : ‖P.symm u - a‖ ≤
      |G n| * (|b n| * R + (L n)^(-(2 : ℝ))*R^3) * ‖v‖ := by
    rw [← W.symm.norm_map (P.symm u-a), map_sub, ha, W.symm_apply_apply]
    exact hBefore j hj v hv
  change ‖W.symm u - x.F.free (duration d) v‖ ≤ _
  rw [← W.symm_apply_apply (x.F.free (duration d) v), ← ha, ← map_sub, W.symm.norm_map]
  have hSplit : u-a = P (P.symm u-a) + (P a-a) := by
    rw [map_sub, P.apply_symm_apply]
    abel
  rw [hSplit]
  refine (norm_add_le _ _).trans ?_
  rw [P.norm_map]
  refine (add_le_add hPart hPlace).trans ?_
  simp only [abs_of_nonneg hK, abs_of_nonneg (add_nonneg (abs_nonneg (G n)) hK)]
  calc
    _ ≤ |G n| * (|b n| * R + (L n)^(-(2 : ℝ))*R^3) * ‖v‖ +
      K * (|b n| * R + (L n)^(-(2 : ℝ))*R^3) * ‖v‖ := by
      gcongr
      exact le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (zero_le_one.trans hR))
    _ = _ := by ring


/-- Supply the literal low field of `RareReturnOutgoingPrices` from the signed
normalized comparison before the actual final placement. -/
theorem rareReturn_outgoing_low_of_registered_placement (w : Field x) (d : History)
    (L b γ : ℕ → ℝ) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) {m : ℝ} (hm : 0 ≤ m)
    (g : ℕ → Amp) (hg : ∀ n, Amplitude (g n))
    (hCentre : ∀ k : ℕ, ∃ B ≥ (0 : ℝ), ∀ᶠ n in atTop,
      X k (toEnergy c (g n)) ∧ xNorm k (toEnergy c (g n)) ≤ B ∧ normAmp (g n) ≤ B)
    (A : ℕ → Unitary x.H x.H) {D : ℝ} (hD : 0 < D)
    (hFix : ∀ᶠ n in atTop, ∀ v, boundedEnergy x D v → A n v = v)
    {G B : ℕ → ℝ} (hG : subpower atTop L G 0) (hB : subpower atTop L B 0)
    (hBefore : ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      ‖(S.displacement (g n)).symm ((rareReturnOutgoingPlacement (A n) (L n)).symm
        (rareReturnOutgoingActual w d L b γ n v)) - x.F.free (duration d) v‖ ≤
        |G n| * (|b n| * (2 : ℝ)^j + (L n)^(-(2 : ℝ))*((2 : ℝ)^j)^3) * ‖v‖)
    (hBand : ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(9/10 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      x.F.energy.graphBound (2*m) (rareReturnOutgoingActual w d L b γ n v)
        (|B n| * ((2 : ℝ)^j)^(2*m) * ‖v‖)) :
    ∃ C₀ ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      x.F.energy.graphBound m (rareReturnOutgoingActual w d L b γ n v)
        (C₀ * ((2 : ℝ)^j)^m * ‖v‖) := by
  have hRestored := rareReturn_outgoing_restored_graphs d S hF g hg hCentre
  obtain ⟨C, hC, hGraph⟩ := hRestored 2 (by norm_num)
  obtain ⟨G', hG', hBall⟩ := rareReturn_outgoing_uniform_ball_of_low_placement
    w d L b γ S hF g hL A hD hFix hC hGraph hG hBefore
  exact rareReturn_outgoing_low_of_normalized w d L b γ S g hL hb hm
    hRestored hG' hB hBall hBand

end QG.Scalar.Fields
