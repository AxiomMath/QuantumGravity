import QG.Scalar.Integration.Experiments.RegisteredMarkedGrowth
import QG.Scalar.Integration.Placement.RegisteredPlacedHeads
import QG.Scalar.Integration.Emission.RegisteredReserveProtection

/-! The placed final and stopped inverse orders for the literal marked
family. The same localized table supplies the binding and both shifts. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.Marked.Opening

open ScalarModel ScalarModel.BH Witness Boson
open QG.Scalar.Binding.MovingShiftGraph (HeadBand)
open QG.Scalar.Microscopic.RadialEmissionBank (completion)
open RegisteredHead (OnStrips)
open private placed_inverse_of_heads from QG.Scalar.Integration.Placement.RegisteredPlacedHeads

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S n}
    {O : RegisteredReserveInputs (.marked T)} (L : Opening O)
    (H : L.Bounds) (P : PrincipalFactors c)

local notation "X₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
set_option quotPrecheck false in
local notation "E" => (elementaryBoundary c).boundary.fock.energy
local notation "F" => L.family H P
local notation "V" => P.placement.map

theorem placed_inverse {q : ℝ} (hq : 0 ≤ q)
    (hV : PowerOrderOn E (V).symm univ (lateInverseOrder q) q)
    (strips : OnStrips X₀ n V)
    (band : HeadBand X₀ (fun j v => (V) (O.Q j v)) r)
    (radial : ∀ j v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch X₀ (true,j) 0).reads v → (V) v = v)
    (hg : CompletionGrowth E (completion L.bank)) :
    PowerOrderOn E ((finalLateMap F).trans V).symm univ (lateInverseOrder q) q ∧
    PowerOrderOn E ((stoppedLateMap F).trans V).symm univ (lateInverseOrder q) q := by
  let M := QG.Scalar.Binding.OccupiedColumn.Reserve.shifts (.marked T) O.analyse O.budget O.heads
    O.actions O.covariance O.lateApart
  obtain ⟨_, _, hb, ho, he, hR⟩ := L.family_maps H P
  exact placed_inverse_of_heads T.chains (L.clock P) M (F) (V) hb ho he hR rfl O.growth
    (QG.Scalar.Binding.OccupiedColumn.Reserve.oldBand (.marked T) O.analyse O.budget O.heads) O.band
    (L.emission_after_occupied P hg.inverse)
    (fun j v => RegisteredEmission.Reserve.binding_supported T (O.fixed j v) (O.scalar j v))
    (fun j v => RegisteredEmission.Reserve.binding_radial T L.sources true 0 j v)
    hq hV strips band radial hg

end QG.Scalar.Integration.Marked.Opening
