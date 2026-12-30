import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealImpulsePrices
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColour
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerBall

/-! A common phase and the same sequence of displacements through each
of the eleven signed letters on bounded-count inputs. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open private outgoing_subpower_of_comp outgoing_bounded_counts_small
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingIdealWord
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ}

/-- Exact impulse, wait and boundary conditions on the frames. The end of
each colour is the starting displacement of the next letter. -/
structure PulseFrames (A : Shear c) (T : ℝ) (a : Amp) (L b : ℝ) (g : Amp) where
  labels : ℕ → Amp
  angle : ℕ → ℝ
  valid : ∀ j ≤ 11, Amplitude (labels j)
  start : labels 0 = 0
  finish : labels 11 = g
  impulse : 1 ≤ L → ∀ j, j = 2 ∨ j = 8 →
    let e := (b : ℂ) • innerPulseImpulseEdge T a L j
    labels (j+1) =ᵐ[volume] idealImpulseExit A L (labels j) e ∧
      angle j = idealImpulseAngle A L (labels j) e
  wait : labels 6 = freeFlight T (labels 5) ∧ angle 5 = 0

def PulseFrames.phase {A : Shear c} {T : ℝ} {a g : Amp} {l t : ℝ}
    (F : PulseFrames A T a l t g) : ℝ := -(∑ j ∈ Finset.range 11, F.angle j)

/-- The two drift labels may be chosen in their common support annulus.
The installed displacement depends only on their a.e. classes. -/
theorem PulseFrames.impulse_label {A : Shear c} {T L b : ℝ} {a g : Amp}
    (F : PulseFrames A T a L b g) (S : Sectors x.H) (hL : 1 ≤ L) (ha : Amplitude a)
    {j : ℕ} (hj : j = 2 ∨ j = 8) :
    let e := (b : ℂ) • innerPulseImpulseEdge T a L j
    let f := idealImpulseExit A L (F.labels j) e
    let l := Function.update F.labels (j+1) f
    l j = F.labels j ∧ l (j+1) = f ∧
    ∀ (U : ℕ → Unitary x.H x.H) (u : x.H.E),
      idealMovingLetter S U F.labels F.angle j u = idealMovingLetter S U l F.angle j u := by
  intro e f l
  have hl := zero_lt_one.trans_le hL
  have he : Amplitude e := amplitude_smul _ (innerPulseImpulseEdge_valid hl ha hj)
  have hf : Amplitude f := idealImpulseExit_valid A hl (F.valid j (by omega)) he
  have hD := S.displacement_congr (F.valid (j+1) (by omega)) hf (F.impulse hL j hj).1
  have h₀ : l j = F.labels j := Function.update_of_ne (by omega) _ _
  have h₁ : l (j+1) = f := Function.update_self _ _ _
  refine ⟨h₀,h₁,?_⟩
  intro U u
  rw [idealMovingLetter,idealMovingLetter,h₀,h₁,hD]

private theorem innerPulse_cases {j : ℕ} (hj : j < 11) :
    (j = 2 ∨ j = 8) ∨ j = 5 ∨ ∃ i t, innerPulseColourSlot j = some (i,t) := by
  interval_cases j <;> simp [innerPulseColourSlot]

set_option maxHeartbeats 1200000 in
/-- On each incident dyad, the eight colour differences suffice for
the full inner ball price. Only the powers of the zero-strength
word are used. The phase is fixed by the frames before the dyad. -/
theorem innerBall_of_colour_steps (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) {Z : Unitary x.H x.H} {V : Fin 2 → ℝ → Unitary x.H x.H}
    (hZ : Z = (V 0 1).trans (V 1 1)) (hInv : ∀ i, (V i 1).symm = V i (-1))
    (hFlow : ∀ m : ℕ, ∃ C > (0 : ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ i,
      RareReturnOrderedPowerFlow (S.fock (l*c.hbar)).energy (V i) m C)
    (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) (T : ℝ) {a : Amp} (ha : Annular a)
    {g : ℕ → Amp} (F : ∀ n, PulseFrames A T a (L n) (b n) (g n))
    {k : ℕ} (hk : 1 ≤ k) {G : ℕ → ℝ} (hG : subpower atTop L G 0)
    (hColour : ∀ᶠ n in atTop, ∀ {j i t}, j < 11 → innerPulseColourSlot j = some (i,t) →
      ∀ {R D : ℝ}, 1 ≤ R → R ≤ 2*(L n)^(1/100 : ℝ) → 0 ≤ D →
      ∀ {u : x.H.E}, (∀ m ≤ k, x.F.energy.graphBound m u (R^m*D)) →
      let U := innerPulseLetter x A S B V T a (L n) (b n)
      let V₀ := innerPulseLetter x A S B V T a (L n) 0
      ‖idealMovingLetter S U (F n).labels (F n).angle j u - V₀ j u‖ ≤
        |G n| *(|b n| *R + (L n)^(-(2 : ℝ))*R^3)*D) :
    InnerBall x A S B Z T a g L b (fun n => (F n).phase) := by
  obtain ⟨δ,M,hδ,hM,hSupp⟩ := ha.2.2
  obtain ⟨C,I,hC,hI,hCs,hIs,hImpulse⟩ :=
    innerPulseImpulse_prices A S B hF ha.1 hδ (hδ.trans hM).le hSupp 0
  obtain ⟨D₀,hD₀⟩ := hb
  have hSmall := outgoing_bounded_counts_small (b := b) hL (le_max_right D₀ 0)
    (fun n => (hD₀ n).trans (le_max_left _ _)) (outgoing_subpower_of_comp hL hCs)
  obtain ⟨K,hK,hWord⟩ := innerPulse_norm_of_differences A S B hF hZ hInv hFlow k
  let J n := |G n| + I (L n)
  have hJ : subpower atTop L J 0 := by
    have hI' (n : ℕ) : |I (L n)| = I (L n) := abs_of_nonneg (zero_le_one.trans (hI _))
    simpa only [hI', J] using subpower_zero_add hL hG (outgoing_subpower_of_comp hL hIs)
  have hConst : subpower atTop L (fun _ => 8*K) 0 := by
    intro ε hε
    simpa only [Function.comp_apply,zero_add] using
      ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop |8*K|
  refine ⟨_,closing_pair_subpower_mul hL hConst hJ,?_⟩
  filter_upwards [hL.eventually_ge_atTop 1,hSmall,hColour] with n hn hSmall hColour
  intro d hd v hv
  let r := (2:ℝ)^d
  let l := L n
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hl : 0 < l := zero_lt_one.trans_le hn
  have hi := zero_le_one.trans (hI l)
  have hJ₀ : 0 ≤ J n := add_nonneg (abs_nonneg _) hi
  have hK₀ := zero_le_one.trans hK
  have hCap : ∀ᵐ e ∂x.F.energy.law v, e ≤ 2*r :=
    hv.mono fun e he => (le_add_of_nonneg_left zero_le_one).trans he.2.1
  have hRange : 1 ≤ 2*r := by linarith
  rw [← congrArg S.displacement (F n).finish, abs_of_nonneg (show 0 ≤ 8*K*J n by positivity)]
  refine (hWord hn hRange hCap T a (b n) (F n).phase (J n) (F n).labels (F n).angle
    (F n).start (by simp [PulseFrames.phase]) ?_).trans ?_
  · intro j hj u D hu
    have hD : 0 ≤ D := by
      obtain ⟨w,_,hw⟩ := hu 0 (Nat.zero_le k)
      simpa only [pow_zero,one_mul] using (norm_nonneg _).trans hw
    have hAll : 0 ≤ |b n| *(2*r)+l^(-(2:ℝ))*(2*r)^3 := by positivity
    rcases innerPulse_cases hj with hKick | rfl | ⟨i,t,hSlot⟩
    · have hSmall' : C (L n) * |b n| ≤ 1 := by
        rw [mul_comm, ← abs_of_nonneg (hC (L n))]
        exact hSmall
      obtain ⟨hIn,hOut,hLetter⟩ := (F n).impulse_label S hn ha.1 hKick
      rw [hLetter]
      let labels := Function.update (F n).labels (j+1)
        (idealImpulseExit A (L n) ((F n).labels j)
          ((b n : ℂ) • innerPulseImpulseEdge T a (L n) j))
      have hKick' := (hImpulse V T hl (b n) hSmall' labels (F n).angle hKick
        (by unfold labels; rw [hIn]; exact (F n).valid j hj.le) (by unfold labels; rw [hIn]; exact hOut)
        (by unfold labels; rw [hIn]; exact ((F n).impulse hn j hKick).2)
        (fun m hm => hu m (hm.trans (by simpa using hk : max 1 0 ≤ k)))).2.1
      refine hKick'.trans ?_
      rw [mul_assoc (I l) |b n|]
      have hIJ : I l ≤ J n := le_add_of_nonneg_left (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hIJ (le_add_of_nonneg_right (by positivity)) (by positivity) hJ₀) hD
    · have hw := (innerPulseWait_prices A S B hF V T a l (b n) (F n).labels (F n).angle
        ((F n).valid 5 (by decide)) (F n).wait.1 (F n).wait.2 (hu 0 (Nat.zero_le k))).1
      rw [hw,sub_self,norm_zero]
      exact mul_nonneg (mul_nonneg hJ₀ hAll) hD
    · have hIncl := mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)
      exact (hColour hj hSlot hRange hIncl hD hu).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right hi) hAll) hD)
  · change K*J n * (|b n| *(2*r) + l^(-(2:ℝ))*(2*r)^3) * ‖v‖ ≤
      8*K*J n * (|b n| *r + l^(-(2:ℝ))*r^3) * ‖v‖
    have hLoss : |b n| *(2*r) + l^(-(2:ℝ))*(2*r)^3 ≤
        8*(|b n| *r + l^(-(2:ℝ))*r^3) := by
      nlinarith [mul_nonneg (abs_nonneg (b n)) (zero_le_one.trans hr)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLoss
      (mul_nonneg hK₀ hJ₀)) (norm_nonneg _)).trans_eq (by ring)

end QG.Scalar.Dynamics.Radiation
