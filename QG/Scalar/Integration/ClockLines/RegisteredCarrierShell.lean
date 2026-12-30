import QG.Scalar.Integration.ClockLines.RegisteredCarrierLegs
import QG.Scalar.Integration.Placement.RegisteredClockShell
import QG.Scalar.Scattering.Collision.Generators.Core

/-! Apply the carrier calculation on the entire inverse-placed
line projection. This supplies the shell for occupied installation
and the count estimate for every product on the two registered fits. -/

noncomputable section
open Filter Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation
open Canonical.BodyPlacement (Supported)
open Scattering (wave_extensionality)
open QG.Scalar.Binding.OccupiedHard (HardFraction)
open private zero_supported from QG.Scalar.Integration.Placement.RegisteredClockShell

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {Z : RegisteredClockBlocks} {V : FactorMap (elementaryBoundary c)}
local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

def OnCarrier (Z : RegisteredClockBlocks) {c : Constants} (V : FactorMap (elementaryBoundary c)) :
    Prop :=
  ∀ j ≥ Z.s.floor, ∀ u, Supported (elementaryInputs c).witness (Z.inversePlaced V.map j u)
    (fun _ k _ => CarrierLegs c j k)

theorem OnCarrier.shell (h : Z.OnCarrier V)
    (actions : ∀ j, Z.s.floor ≤ j → Z.PutActions c j)
    (recoil : ∀ j, Z.s.floor ≤ j → ∀ u,
      QG.Scalar.Binding.RowMomentum.cut X (Metric.closedBall 0 (r j / 50)) (Z.put j u) = Z.put j u) :
    Z.Shell V (1/4) 4 := by
  refine ⟨by norm_num, by norm_num, actions, recoil, ?_, ?_, ?_⟩
  · intro j hj u n
    filter_upwards [h j hj u n] with k hk σ hσ
    exact (hk σ hσ).bounds.1
  · intro j hj u n
    filter_upwards [h j hj u n] with k hk σ hσ
    exact (hk σ hσ).bounds.2.1
  · intro j hj u n
    filter_upwards [h j hj u n] with k hk σ hσ
    exact (hk σ hσ).bounds.2.2.2

/-- A hard leg on the full inverse-placed range, including unused
clock multiplicities. This test precedes the recoil and action laws. -/
theorem OnCarrier.hard (h : Z.OnCarrier V) {Q : ℕ → Op completedHilbert}
    (hQ : Q = Z.Q V.map) (j : ℕ) (v : completedHilbert.E) :
    HardFraction X (1/20) (Q j v) := by
  rw [hQ]
  refine Z.on_Q V.map (j := j) (p := HardFraction X (1/20)) (zero_supported _) ?_ v
  intro hj u n
  filter_upwards [h j hj u n] with k hk σ hσ
  exact (hk σ hσ).bounds.2.2.2

private theorem projected {x : Realized c} {v : x.H.E} {j : ℕ} {b : ℝ}
    (hp : 13 + growth (r j)^16 * (r j * (r j / 5)) ≤ b)
    (h : Supported x v (fun _ k _ => CarrierLegs c j k)) :
    x.F.number.P (Iic b) v = v := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [x.F.count (Iic b) measurableSet_Iic n v, h n] with k he hk
  rw [he]
  split
  · rfl
  · rename_i hn
    ext σ
    exact (not_ne_iff.mp fun ha => hn ((hk σ ha).bounds.2.2.1.trans hp)).symm

/-- The number graph is priced on all physical outputs at that dyad.
The zero projections at earlier dyads are included. -/
theorem OnCarrier.number (h : Z.OnCarrier V) {Q : ℕ → Op completedHilbert}
    (hQ : Q = Z.Q V.map) :
    ∃ T ≥ (0:ℝ), ∀ j v, (X).F.number.P (Iic (T * r j ^ 3)) (Q j v) = Q j v := by
  obtain ⟨T, ht, hp⟩ := carrier_price
  refine ⟨T, ht, ?_⟩
  intro j v
  rw [hQ]
  exact Z.on_Q V.map (j := j)
    (p := fun w => (X).F.number.P (Iic (T * r j ^ 3)) w = w)
    (map_zero _) (fun hj u => projected (hp j) (h j hj u)) v

end QG.Scalar.Integration.RegisteredClockBlocks
