import QG.Scalar.Scattering.LowerClock.LowerGainFlow
import QG.Scalar.Scattering.LowerClock.LowerGainGate
import QG.Scalar.Scattering.LowerClock.LowerGainPrices
import QG.Scalar.Scattering.LowerClock.LowerGainTotal
import QG.Scalar.Scattering.LowerClock.LowerSpliceClip
import QG.Scalar.Scattering.LowerClock.LowerTotalClip
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellPairEstimate
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialFixedCount

/-! Rapid occupation decay of the energy commutator of the installed insertion. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Canonical Fields LogMass RadialGroup

open private rareReturn_cutoff_sup from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialFixedCount
open private rareReturn_weightCore from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialTotalWeight

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ}

/-- On every exact input occupation the weighted energy commutator of the
registered lower insertion decays faster than every inverse occupation power. -/
theorem lowerGain_insert_decay (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) (L : LowerClock.Data p A ϑ d B)
    (G : LowerClockGatedOperator p A ϑ d B) (hrows : LowerOrdinaryRows p A)
    (hgain : LowerGainOrdinaryRows p A) (i : ℕ) :
    let E := rareReturn_lowerWeight x B 1
    let U := unitaryOp (L.insert.run 1)
    LowerCountDecay x (rareReturn_lowerWeight x B (i : ℝ) * (E * U - U * E)) := by
  intro E U
  have hB : 0 ≤ B := G.energy.1.le
  obtain ⟨D, hD, hcut⟩ := rareReturn_cutoff_sup ϑ
  obtain ⟨M, hM, hprice⟩ := lowerGain_band_price h g B
  let Ec := rareReturn_weightCore (x := x) (B := B) (q := 1) zero_le_one
  let X := lowerClock_spliceAction g L.total G
  have hclip := lowerSpliceClip g L.total G h.ratio_eq h.mark_radius hrows
    (lowerTotalClip h g hr L.total (UpperClock.carrier_star_eq_neg L.total) hB)
  have hdec (r : ℕ) := lowerGain_splice_decay G h.ratio_eq h.mark_radius hrows hgain g L.total r
    (lowerGain_total_decay h g hr hB L.total (occupationRadialCarrier_restScreen x ϑ _)
      hD hcut hM hprice r)
  have hflow := lowerGain_flow_decay L.insert E Ec X (fun _ => rfl)
    (rareReturn_lowerClock_insert_derivative G h.ratio_eq h.mark_radius hrows
      g L.total L.insert L.lifted) hclip hdec (t := 1) (by norm_num)
  exact hflow.left (rareReturn_lowerWeight x B (i : ℝ))

end QG.Scalar.Scattering
