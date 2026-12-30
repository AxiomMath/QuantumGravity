import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetFrames
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingLettersBase
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingOrders

/-! Graph transport through the two impulses on power-small paths. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields QG.Spectral
open private outgoing_subpower_of_comp from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingIdealWord
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private graphBound_cis from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingOrders
open private cis_neg_mul from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {N : ℕ} {L b : ℕ → ℝ}

theorem powerTransport_impulse (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (V : Fin 2 → ℝ → Unitary x.H x.H)
    (T : ℝ) {a : Amp} (ha : Annular a) (hL : Tendsto L atTop atTop)
    (d : ℕ) (hd : 32 ≤ d) (hb : ∀ᶠ n in atTop, |b n| ≤ (L n)^(-(16:ℝ)/d))
    {w : SplittingWindows N c} {B₀ : ℕ → Op x.H} {q : ℕ}
    {G : ℕ → ℝ} {Y v : ℕ → Amp} {X : ℕ → ℕ → Amp} {θ : ℕ → ℕ → ℝ}
    (hRun : ∀ᶠ n in atTop, PulsePowerRun w S B₀ A T a (L n) (b n) (G n) q d 11
      (Y n) (v n) (X n) (θ n))
    {j : ℕ} (hj : j = 2 ∨ j = 8) :
    PulseTransport x L (fun n => pulseMovingLetter S (innerPulseLetter x A S B V T a (L n) (b n) j)
      (powerLabel (L n) (X n) j) (powerLabel (L n) (X n) (j+1))) := by
  intro m hm ξ hξ
  obtain ⟨K,hK,hKG,hPrice⟩ := powerImpulse_prices A S B hF T ha d hd m
  have hCost := outgoing_subpower_of_comp hL (radialSubpower_mul (radialSubpower_const 2) hKG) ξ hξ
  refine ⟨m,le_rfl,?_⟩
  filter_upwards [hL.eventually_ge_atTop 1,hL.eventually hPrice,hb,hRun,hCost]
    with n hn hPrice hb hRun hCost
  intro R hR _ u D hNorm hu
  have hInc (p : ℕ) (hp : p ≤ max 1 m) : x.F.energy.graphBound p u (R^p*(2*D)) := by
    rw [max_eq_right hm] at hp
    have h := softBall_intermediate x.F.energy (freeOrbit x.F c.quantum).positive hR hNorm hu
      (p := (p : ℝ)) (Nat.cast_nonneg p) (by exact_mod_cast hp)
    rwa [Real.rpow_natCast,mul_comm (2*D)] at h
  have hPhase := (hPrice hn hb V hRun hj hInc).2.2 m le_rfl
  change x.F.energy.graphBound m
    (idealMovingLetter S (innerPulseLetter x A S B V T a (L n) (b n))
      (powerLabel (L n) (X n)) (θ n) j u) _ at hPhase
  have h := graphBound_cis (-(θ n j)) hPhase
  simp only [idealMovingLetter,map_smul,smul_smul,cis_neg_mul,one_smul] at h
  obtain ⟨z,hz,hzN⟩ := h
  refine ⟨z,hz,hzN.trans ?_⟩
  have hCost' : 2 * K (L n) ≤ (L n)^ξ := by
    simpa only [Function.comp_apply,zero_add,
      abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (zero_le_one.trans (hK (L n))))] using hCost
  calc
    K (L n) * R^m * (2*D) = (2*K (L n)) * (D*R^m) := by ring
    _ ≤ (L n)^ξ * (D*R^m) := mul_le_mul_of_nonneg_right hCost'
      (mul_nonneg ((norm_nonneg u).trans hNorm) (pow_nonneg (zero_le_one.trans hR) _))
    _ = (L n)^ξ * D * R^m := by ring

end QG.Scalar.Dynamics.Radiation
