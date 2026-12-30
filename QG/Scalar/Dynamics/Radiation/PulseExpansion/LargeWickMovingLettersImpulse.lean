import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingLettersBase
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingOrders

/-! Transport through the two translated physical impulse letters. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private outgoing_subpower_of_comp outgoing_bounded_counts_small
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingIdealWord
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private graphBound_cis from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingOrders
open private cis_neg_mul from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ}

theorem pulseTransport_impulse (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (V : Fin 2 → ℝ → Unitary x.H x.H)
    (T : ℝ) {a : Amp} (ha : Annular a) (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    {g : ℕ → Amp} (W : ∀ n, PulseFrames A T a (L n) (b n) (g n))
    {j : ℕ} (hj : j = 2 ∨ j = 8) :
    PulseTransport x L (fun n => pulseMovingLetter S (innerPulseLetter x A S B V T a (L n) (b n) j)
      ((W n).labels j) ((W n).labels (j+1))) := by
  intro m hm ξ hξ
  obtain ⟨δ, M, hδ, hδM, hSupp⟩ := ha.2.2
  obtain ⟨C, G, hC, hG, hCgrow, hGgrow, hPrice⟩ :=
    innerPulseImpulse_prices A S B hF ha.1 hδ (hδ.trans hδM).le hSupp m
  obtain ⟨D, hD⟩ := hb
  have hSmall := outgoing_bounded_counts_small (b := b) hL (le_max_right D 0)
    (fun n => (hD n).trans (le_max_left _ _)) (outgoing_subpower_of_comp hL hCgrow)
  have hCost := outgoing_subpower_of_comp hL (radialSubpower_mul (radialSubpower_const 2) hGgrow) ξ hξ
  refine ⟨m, le_rfl, ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1, hSmall, hCost] with n hn hSmall hCost
  intro R hR _ v B₁ hNorm hv
  let F := W n
  let U := innerPulseLetter x A S B V T a (L n) (b n)
  let e := (b n : ℂ) • innerPulseImpulseEdge T a (L n) j
  let g' := idealImpulseExit A (L n) (F.labels j) e
  let labels := Function.update F.labels (j+1) g'
  obtain ⟨hIn, hOut, hSame⟩ := F.impulse_label S hn ha.1 hj
  change labels j = F.labels j at hIn
  change labels (j+1) = g' at hOut
  have hSame' : idealMovingLetter S U F.labels F.angle j v =
      idealMovingLetter S U labels F.angle j v := hSame U v
  have hSmall' : C (L n) * |b n| ≤ 1 := by
    simpa only [abs_of_nonneg (hC (L n)), mul_comm (|b n|)] using hSmall
  have hInc (p : ℕ) (hp : p ≤ max 1 m) : x.F.energy.graphBound p v (R^p * (2*B₁)) := by
    rw [max_eq_right hm] at hp
    have h := softBall_intermediate x.F.energy (freeOrbit x.F c.quantum).positive hR hNorm hv
      (p := (p : ℝ)) (Nat.cast_nonneg p) (by exact_mod_cast hp)
    rwa [Real.rpow_natCast, mul_comm (2*B₁)] at h
  have hPrice := hPrice V T (zero_lt_one.trans_le hn) (b n) hSmall' labels F.angle hj
    (by rw [hIn]; exact F.valid j (by omega))
    (by rw [hOut, hIn]) (by rw [hIn]; exact (F.impulse hn j hj).2) hInc
  have hPhase := hPrice.2.2 m le_rfl
  change x.F.energy.graphBound m (idealMovingLetter S U labels F.angle j v) _ at hPhase
  rw [← hSame'] at hPhase
  have h := graphBound_cis (-F.angle j) hPhase
  simp only [idealMovingLetter, map_smul, smul_smul, cis_neg_mul, one_smul] at h
  obtain ⟨z, hz, hzN⟩ := h
  refine ⟨z, hz, hzN.trans ?_⟩
  have hCost' : 2 * G (L n) ≤ (L n)^ξ := by
    simpa only [Function.comp_apply, zero_add,
      abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (zero_le_one.trans (hG (L n))))] using hCost
  calc
    G (L n) * R^m * (2*B₁) = (2*G (L n)) * (B₁*R^m) := by ring
    _ ≤ (L n)^ξ * (B₁*R^m) := mul_le_mul_of_nonneg_right hCost'
      (mul_nonneg ((norm_nonneg v).trans hNorm) (pow_nonneg (zero_le_one.trans hR) _))
    _ = (L n)^ξ * B₁ * R^m := by ring

end QG.Scalar.Dynamics.Radiation
