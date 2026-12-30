import QG.Scalar.Dynamics.Radiation.SoftModes.SoftClock
import QG.Scalar.Dynamics.Radiation.Counting.RareReturnOutgoingEntryGraph
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingFirstKickCut
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingTailMoments

/-! Comparison with the two-colour wait on the untruncated first kick. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation
open ScalarModel Boson Recognition Scattering QG.Spectral Fields

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ}

/-- Take one coefficient for a whole family of columns and dates.
The threshold beyond which a price holds may depend on the loss. -/
theorem subpower_of_eventual_prices (hL : Tendsto L atTop atTop) (P : ℕ → ℝ → Prop)
    (hMono : ∀ᶠ n in atTop, ∀ a b, 0 ≤ a → a ≤ b → P n a → P n b)
    (hPrice : ∀ ε > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, P n (C*(L n)^ε)) :
    ∃ G : ℕ → ℝ, subpower atTop L G 0 ∧ ∀ᶠ n in atTop, P n |G n| := by
  let D (n : ℕ) := {a : ℝ | 0 ≤ a ∧ P n a}
  let G n := sInf (D n)+1
  have hLower (n : ℕ) : BddBelow (D n) := ⟨0,fun _ ha => ha.1⟩
  have hNonneg (n : ℕ) (hn : (D n).Nonempty) : 0 ≤ G n :=
    add_nonneg (le_csInf hn fun _ ha => ha.1) zero_le_one
  refine ⟨G,?_,?_⟩
  · intro ε hε
    obtain ⟨C,hC,hPrice⟩ := hPrice (ε/2) (half_pos hε)
    filter_upwards [hPrice,hL.eventually_ge_atTop 1,
      ((tendsto_rpow_atTop (half_pos hε)).comp hL).eventually_ge_atTop (C+1)]
      with n hn hLn hGrow
    have hL₀ := zero_lt_one.trans_le hLn
    have hMem : C*(L n)^(ε/2) ∈ D n := ⟨by positivity,hn⟩
    rw [abs_of_nonneg (hNonneg n ⟨_,hMem⟩),zero_add]
    calc
      _ ≤ C*(L n)^(ε/2) + 1 := add_le_add (csInf_le (hLower n) hMem) le_rfl
      _ ≤ (C+1)*(L n)^(ε/2) := by
        rw [add_mul,one_mul]
        exact add_le_add le_rfl (Real.one_le_rpow hLn (half_pos hε).le)
      _ ≤ (L n)^(ε/2)*(L n)^(ε/2) := mul_le_mul_of_nonneg_right hGrow (by positivity)
      _ = _ := by rw [← Real.rpow_add hL₀, add_halves]
  · obtain ⟨C,hC,hPrice⟩ := hPrice 1 one_pos
    filter_upwards [hPrice,hL.eventually_gt_atTop 0,hMono] with n hn hLn hM
    have hD : (D n).Nonempty := ⟨C*(L n)^(1:ℝ),by positivity,hn⟩
    obtain ⟨a,ha,ha'⟩ := exists_lt_of_csInf_lt hD (show sInf (D n) < G n by
      unfold G; exact lt_add_one _)
    exact hM a _ ha.1 (ha'.le.trans (le_abs_self _)) ha.2

/-- The same error coefficient works at every signed time on all the low
incident dyads. Both sides contain the full, unprojected first kick. -/
def PulseInnerWait (x : Realized c) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (Z : Unitary x.H x.H) (f : Amp) (L b : ℕ → ℝ) : Prop :=
  ∃ G : ℕ → ℝ, subpower atTop L G 0 ∧ ∀ᶠ n in atTop, ∀ j : ℕ,
    (2:ℝ)^j ≤ (L n)^(1/100:ℝ) → ∀ v,
    rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10:ℝ)) → ∀ T : ℝ,
    let u := rareReturnOutgoingClosingInput A S B f (L n) (b n) v
    ‖rareReturnOutgoingClosingWait S T (L n) u -
        Z.symm (x.F.free (L n*T) (Z u))‖ ≤
      |G n| * (1+|T|/c.hbar) * ((L n)^(-(2:ℝ))*((2:ℝ)^j)^3) * ‖v‖

private theorem soft_wait_cut (U Z : Unitary x.H x.H) (t : ℝ)
    (u v : x.H.E) {a d : ℝ} (ha : ‖u-v‖ ≤ a)
    (hd : ‖U.symm (x.F.free t (U v)) - Z.symm (x.F.free t (Z v))‖ ≤ d) :
    ‖U.symm (x.F.free t (U u)) - Z.symm (x.F.free t (Z u))‖ ≤ 2*a+d := by
  let W (Q : Unitary x.H x.H) (y : x.H.E) := Q.symm (x.F.free t (Q y))
  have h (Q : Unitary x.H x.H) : ‖W Q u - W Q v‖ ≤ a := by
    rw [show W Q u - W Q v = Q.symm (x.F.free t (Q (u-v))) by simp only [W,map_sub],
      Q.symm.norm_map,Scattering.free_norm,Q.norm_map]
    exact ha
  calc
    _ ≤ ‖W U u - W U v‖ + ‖W U v - W Z v‖ + ‖W Z v - W Z u‖ := by
      simpa only [W,dist_eq_norm] using dist_triangle4 (W U u) (W U v) (W Z v) (W Z u)
    _ ≤ a+d+a := add_le_add (add_le_add (h U) hd) (by rw [norm_sub_rev]; exact h Z)
    _ = _ := by ring

private theorem soft_wait_price {K M ε T l R v : ℝ}
    (hε : 0 < ε) (hl : 1 ≤ l) (hR : 1 ≤ R) (hv : 0 ≤ v) :
    2*(Real.exp 1/l^2*v)+K*(1+|T|/c.hbar)*l^(-2+ε)*R^3*(M*v) ≤
      ((2*Real.exp 1+K*M)*l^ε)*(1+|T|/c.hbar)*(l^(-(2:ℝ))*R^3)*v := by
  have hl₀ := zero_lt_one.trans_le hl
  have hT := div_nonneg (abs_nonneg T) c.quantum.le
  have hScale : 1/l^2 ≤ l^(-2+ε) := by
    rw [one_div,← Real.rpow_two,← Real.rpow_neg hl₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  calc
    _ ≤ 2*Real.exp 1*(1+|T|/c.hbar)*l^(-2+ε)*R^3*v+
        K*(1+|T|/c.hbar)*l^(-2+ε)*R^3*(M*v) := by
      refine add_le_add ?_ le_rfl
      have hR' : 1 ≤ R^3 := one_le_pow₀ hR
      calc
        _ = 2*Real.exp 1*1*(1/l^2)*1*v := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hT
    _ = _ := by rw [Real.rpow_add hl₀]; ring

set_option maxHeartbeats 1200000 in
/-- Compare with the inner wait directly, using the capped first kick
and its laboratory moments before the two unitaries separate. -/
theorem pulse_inner_wait_of_entry (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (B : WhiteBasis) {f : Amp} (hf : Annular f)
    (Z : Unitary x.H x.H) (hClock : SoftClockBound x Z)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    (hEntry : ∀ m : ℕ, ∃ J : ℕ → ℝ, subpower atTop L J 0 ∧
      ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
        rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
        x.F.energy.graphBound m ((x.F.scaling (L n)).symm (x.J.symm (x.F.scaling (L n) v)))
          (|J n| * ((2 : ℝ)^j)^m * ‖v‖)) :
    PulseInnerWait x A S B Z f L b := by
  let P (n : ℕ) (a : ℝ) := ∀ j : ℕ, (2:ℝ)^j ≤ (L n)^(1/100:ℝ) → ∀ v,
    rareReturnOutgoingBand x.F.energy v ((2:ℝ)^j) ((L n)^(9/10:ℝ)) → ∀ T : ℝ,
    let u := rareReturnOutgoingClosingInput A S B f (L n) (b n) v
    ‖rareReturnOutgoingClosingWait S T (L n) u -
        Z.symm (x.F.free (L n*T) (Z u))‖ ≤
      a * (1+|T|/c.hbar) * ((L n)^(-(2:ℝ))*((2:ℝ)^j)^3) * ‖v‖
  refine subpower_of_eventual_prices hL P ?_ ?_
  · filter_upwards [hL.eventually_gt_atTop 0] with n hn
    intro a d ha had h j hj v hv T u
    have hT := div_nonneg (abs_nonneg T) c.quantum.le
    exact (h j hj v hv T).trans (by gcongr)
  intro ε hε
  obtain ⟨η,⟨hη,hη'⟩,m,K,hK,hClock⟩ := hClock ε hε
  have hTail := rareReturn_outgoing_first_kick_cut_error A S hF B hf L b hL hb hη hEntry 2
  obtain ⟨D,hD⟩ := hb
  obtain ⟨M,hM,hMoment⟩ := rareReturn_outgoing_capped_frame_moments A S hF hf
    (le_max_right D 0) hη' m
  refine ⟨2*Real.exp 1+K*M,by positivity,?_⟩
  filter_upwards [hTail,hL.eventually hClock,hL.eventually (softKick_firstKick_input A S hF hf hη),
    hL.eventually_ge_atTop 1] with n hTail hClock hSoft hn
  intro j hj v hv T u
  let R := (2:ℝ)^j
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  let V := rareReturnOutgoingFirstKickFrame A S f (L n) (b n)
  let w := x.F.energy.P (Iic (R*(L n)^η)) (V.symm u)
  obtain ⟨hw,hwN,hDist,_⟩ := hTail j hj v hv
  obtain ⟨z,hz,hzN⟩ := hMoment hn hR hj ((hD n).trans (le_max_left _ _)) hw
  have hGap := hClock R hR hj (hSoft R hR (b n) w hw) hz T
  have h₁ := soft_wait_cut (x.J.trans x.energyMap) Z _ u (V w) hDist hGap
  change ‖(x.J.trans x.energyMap).symm ((S.fock c.hbar).free (L n*T)
    ((x.J.trans x.energyMap) u)) - _‖ ≤ _
  rw [← hF]
  have hT := div_nonneg (abs_nonneg T) c.quantum.le
  have hZ : ‖z‖ ≤ M*‖v‖ := hzN.trans (mul_le_mul_of_nonneg_left hwN hM)
  refine h₁.trans (le_trans ?_ (soft_wait_price hε hn hR (norm_nonneg v)))
  have hL₀ := zero_lt_one.trans_le hn
  gcongr

end QG.Scalar.Dynamics.Radiation
