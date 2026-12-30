import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingClockSoftWeight
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingHighNumber

/-! The inverse occupation price on the exact incoming high piece of
the first-kick orbit, before the pre-radial word. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

variable {c : Constants} {x : Realized c}

set_option maxHeartbeats 800000 in
/-- All inverse-count powers on the strict high input are paid by the
actual one-leg ceiling divided by the fixed positive energy floor. -/
theorem rareReturn_outgoing_high_input_inverse_count (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {f : Amp} (hf : Annular f) {η d : ℝ}
    (hη : 0 < η) (hd : 0 < d) :
    ∀ᶠ L : ℝ in atTop, ∀ R : ℝ, 1 ≤ R → ∀ b t : ℝ, ∀ {w : x.H.E},
      x.F.energy.P (Iic (R * L^η)) w = w →
      let E := x.F.energy
      let u := rareReturnOutgoingFirstKickFrame A S f L b w
      let v := E.P (Ioi d) (x.F.free t u)
      ∀ j : ℕ, ‖closingInverseNumber S c.hbar j v‖ ≤ (R * L^η / L / d)^j * ‖w‖ := by
  obtain ⟨δ, M, hδ, hδM, hSupp⟩ := hf.2.2
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hη).eventually_ge_atTop (c.hbar * (2*M))] with L hL hM
  intro R hR b t w hw E u v j
  let K := R * L^η
  have hK : c.hbar*(2*M) ≤ K := hM.trans (le_mul_of_one_le_left (by positivity) hR)
  have hSoft := rareReturn_outgoing_capped_first_kick_soft A S hF hf.1 hδ (hδ.trans hδM).le
    (zero_lt_one.trans_le hL) hK hSupp b t hw
  have hNorm : ‖v‖ ≤ ‖w‖ := calc
    _ ≤ ‖x.F.free t u‖ := response_projection_contract E measurableSet_Ioi _
    _ = ‖u‖ := QG.Scalar.Scattering.free_norm _ _
    _ = ‖w‖ := (rareReturnOutgoingFirstKickFrame (x := x) A S f L b).norm_map w
  have hK₀ : 0 ≤ K / L := by dsimp only [K]; positivity
  have hPrice := rareReturn_outgoing_high_inverse_number S c.quantum.le hK₀ hd j hSoft
  change ‖closingInverseNumber S c.hbar j
    ((S.fock c.hbar).energy.P (Ioi d) (x.F.free t u))‖ ≤
    (K/L/d)^j * ‖(S.fock c.hbar).energy.P (Ioi d) (x.F.free t u)‖ at hPrice
  rw [← hF] at hPrice
  exact hPrice.trans (mul_le_mul_of_nonneg_left hNorm (pow_nonneg (div_nonneg hK₀ hd.le) j))


end QG.Scalar.Fields
