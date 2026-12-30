import QG.Scalar.Scattering.PairComparison.PairComparisonWaves
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

/-! Finite-date reduction on the physical energy representation. -/

noncomputable section
open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x} {w : Field x}
variable {z : Residues p f w} {r s n : ℕ}

/-- Transport the actual physical end column through the spectral map and
undo its own free flight. -/
def datedEnergyColumn (m : Ends z) (i : EndKind n) (t : ℝ) (u : Sector n) : x.H.E :=
  x.F.free (-t) (x.energyMap (m.column i t u))

private theorem dated_free_add (t s : ℝ) (u : x.H.E) :
    x.F.free t (x.F.free s u) = x.F.free (t+s) u := by
  simp only [Fock.free, forwardWave]
  rw [boundedMul x.F.energy (waveBB _) (waveBB _), ← waveAdd,
    show -t / c.hbar + -s / c.hbar = -(t + s) / c.hbar by ring]

private theorem dated_free_inner (t : ℝ) (u v : x.H.E) :
    ⟪x.F.free t v, x.F.free t u⟫_ℂ = ⟪v,u⟫_ℂ := by
  rw [Fock.free, forwardWave, boundedPair x.F.energy (waveBB _) (waveBB _),
    ← waveNeg, ← waveAdd, neg_add_cancel, waveZero, boundedOne]

/-- Each signed date remains on its own end in the measured pairing. -/
theorem tested_datedEnergyColumn (m : Ends z) (i : EndKind r) (j : EndKind s)
    (u : Sector r) (v : Sector s) (t : Dates) :
    tested m i j u v (some t) =
      ⟪datedEnergyColumn m j t.outgoing v, datedEnergyColumn m i t.incoming u⟫_ℂ := by
  rw [tested, ← x.energyMap.inner_map_map, wait_energyMap,
    ← dated_free_inner (-t.outgoing), dated_free_add]
  rw [show -t.outgoing + (t.outgoing - t.incoming) = -t.incoming by ring]
  rfl

/-- The stationary comparison is the pairing of the two opposite half phases. -/
theorem tested_stationaryEnergyColumns (m : Ends z) (i : EndKind r) (j : EndKind s)
    (u : Sector r) (v : Sector s) :
    tested m i j u v none =
      ⟪collision x (-1/2) (p.inject s v), collision x (1/2) (p.inject r u)⟫_ℂ := by
  rw [tested, ← (collisionUnitary x (-1/2)).inner_map_map,
    collisionUnitary_apply, collisionUnitary_apply, collision_add,
    show (-1/2 : ℝ) + 1 = 1/2 by norm_num]

/-- A marked correction is measured against the identity column at the same date. -/
def markedEnergyCorrection (m : Ends z) (i : EndKind n) (t : ℝ) (u : Sector n) : x.H.E :=
  datedEnergyColumn m i t u - datedEnergyColumn m none t u

/-- The physical two-date estimate requires only the three pairings of marked
corrections, alongside the identity-to-stationary pairing. -/
theorem hardError_dated_le_of_energy_pairings (m : Ends z) (i : EndKind r) (j : EndKind s)
    (u : Sector r) (v : Sector s) (a : ℝ) (t : Dates) {B₀ B₁ B₂ B₃ : ℝ}
    (hidentity : ‖⟪datedEnergyColumn m none t.outgoing (rescalePacket a v),
        datedEnergyColumn m none t.incoming (rescalePacket a u)⟫_ℂ -
        tested m none none (rescalePacket a u) (rescalePacket a v) none‖ ≤ B₀)
    (hin : ‖⟪datedEnergyColumn m none t.outgoing (rescalePacket a v),
        markedEnergyCorrection m i t.incoming (rescalePacket a u)⟫_ℂ‖ ≤ B₁)
    (hout : ‖⟪markedEnergyCorrection m j t.outgoing (rescalePacket a v),
        datedEnergyColumn m none t.incoming (rescalePacket a u)⟫_ℂ‖ ≤ B₂)
    (hboth : ‖⟪markedEnergyCorrection m j t.outgoing (rescalePacket a v),
        markedEnergyCorrection m i t.incoming (rescalePacket a u)⟫_ℂ‖ ≤ B₃) :
    hardError m i j u v a (some t) ≤ hardError m none none u v a none + (B₀+B₁+B₂+B₃) := by
  let U := rescalePacket a u
  let V := rescalePacket a v
  let incoming := datedEnergyColumn m none t.incoming U
  let outgoing := datedEnergyColumn m none t.outgoing V
  let incomingCorrection := markedEnergyCorrection m i t.incoming U
  let outgoingCorrection := markedEnergyCorrection m j t.outgoing V
  let W := tested m none none U V none
  let L := (a ^ (r+s-2) : ℝ) * bracketTree p u v
  change ‖(tested m i j U V (some t) - ⟪p.inject s V, p.inject r U⟫_ℂ) / Complex.I - L‖ ≤
    ‖(W - ⟪p.inject s V, p.inject r U⟫_ℂ) / Complex.I - L‖ + (B₀+B₁+B₂+B₃)
  have hcell : tested m i j U V (some t) =
      ⟪outgoing,incoming⟫_ℂ + ⟪outgoing,incomingCorrection⟫_ℂ + ⟪outgoingCorrection,incoming⟫_ℂ + ⟪outgoingCorrection,incomingCorrection⟫_ℂ := by
    rw [tested_datedEnergyColumn, show datedEnergyColumn m j t.outgoing V = outgoing + outgoingCorrection by
      dsimp only [outgoing, outgoingCorrection, markedEnergyCorrection]; abel,
      show datedEnergyColumn m i t.incoming U = incoming + incomingCorrection by
      dsimp only [incoming, incomingCorrection, markedEnergyCorrection]; abel,
      inner_add_left, inner_add_right, inner_add_right]
    ring
  let S := (W - ⟪p.inject s V, p.inject r U⟫_ℂ) / Complex.I - L
  let E := (⟪outgoing,incoming⟫_ℂ - W) + ⟪outgoing,incomingCorrection⟫_ℂ + ⟪outgoingCorrection,incoming⟫_ℂ + ⟪outgoingCorrection,incomingCorrection⟫_ℂ
  have he : (tested m i j U V (some t) - ⟪p.inject s V, p.inject r U⟫_ℂ) / Complex.I - L =
      S + E / Complex.I := by
    rw [hcell]
    dsimp [S, E]
    ring
  rw [he]
  change ‖S + E / Complex.I‖ ≤ ‖S‖ + (B₀+B₁+B₂+B₃)
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_div, Complex.norm_I, div_one]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hidentity hin)) hout)) hboth)

end QG.Scalar.Scattering
