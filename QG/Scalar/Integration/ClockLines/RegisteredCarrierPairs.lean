import QG.Scalar.Integration.ClockLines.RegisteredCarrierShell
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighRestTransfer
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalRegisteredNativeHardFraction

/-! Full carrier support of the inverse-placed two-sided clock cut
from tests on the actual split products. -/

noncomputable section

open MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open QG.Approximation (WeightedAxes)
open QG.Recognition (Total onTotal)
open QG.Canonical.BodyPlacement (Supported)
open QG.Canonical.ClockEntry (Reversal originalJoined blockMate)
open QG.Scalar.Binding (vacancyFock_wave_mate)
open private supportProjection supportProjection_eq_self supportedSpace
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighRestTransfer
open private inversePlaced_mate
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalRegisteredNativeHardFraction
open private shellNeg_preserving from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonMate

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {c : Constants}

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

private def inversePlacedMap (Z : RegisteredClockBlocks)
    (V : Unitary completedHilbert completedHilbert) (j : ℕ) :
    Between (Z.H j) completedHilbert :=
  (Z.entry V j).toContinuousLinearMap ∘L Z.cut j

private theorem carrier_of_total {H : Hilbert} {ι : Type*} {z : ι → H.E} {j : ℕ}
    (T : Between H completedHilbert) (hTotal : Total z)
    (h : ∀ i, Supported X (T (z i)) (fun _ k _ => CarrierLegs c j k)) (u : H.E) :
    Supported X (T u) (fun _ k _ => CarrierLegs c j k) := by
  have hFixed : supportProjection (x := X) (fun _ k _ => CarrierLegs c j k) ∘L T = T :=
    onTotal hTotal (fun i => (supportProjection_eq_self _ _).mpr (h i))
  exact (supportProjection_eq_self _ _).mp (DFunLike.congr_fun hFixed u)

/-- Tests on all split products above the floor supply the full carrier
before registration, with the given placement and the original cut. -/
theorem OnCarrier.of_pairs {Z : RegisteredClockBlocks} {V : FactorMap (elementaryBoundary c)}
    (h : ∀ j ≥ Z.s.floor, ∀ v y,
      Supported X (Z.inversePlaced V.map j ((Z.join j).pair v y))
        (fun _ k _ => CarrierLegs c j k)) : Z.OnCarrier V := by
  intro j hj u
  exact carrier_of_total (inversePlacedMap Z V.map j) (pairTotal (Z.join j))
    (fun a => h j hj a.1 a.2) u

/-- Tests on the split products with their first input in the image of `A`. -/
def CarrierPairSupport (Z : RegisteredClockBlocks) (V : FactorMap (elementaryBoundary c))
    (j : ℕ) (A : Op completedHilbert) : Prop :=
  ∀ v y, Supported X (Z.inversePlaced V.map j ((Z.join j).pair (A v) y))
    (fun _ k _ => CarrierLegs c j k)

private theorem carrier_pulled_of_pairs {Z : RegisteredClockBlocks}
    {V : FactorMap (elementaryBoundary c)} {j : ℕ} {A : Op completedHilbert}
    (h : Z.CarrierPairSupport V j A) (u : (Z.H j).E) :
    Supported X (Z.inversePlaced V.map j ((Z.join j).left.pull A u))
      (fun _ k _ => CarrierLegs c j k) := by
  apply carrier_of_total (inversePlacedMap Z V.map j ∘L (Z.join j).left.pull A)
    (pairTotal (Z.join j)) _ u
  rintro ⟨v, y⟩
  change Supported X (Z.inversePlaced V.map j ((Z.join j).left.pull A ((Z.join j).pair v y))) _
  rw [(Z.join j).first]
  exact h v y

private theorem carrierLegs_neg {j n : ℕ} (k : ScalarModel.Shell n) :
    CarrierLegs c j (-k) ↔ CarrierLegs c j k := by
  simp only [CarrierLegs, Body.energy, frequency, Pi.neg_apply, norm_neg]

private theorem carrier_mate {j : ℕ} {u : completedHilbert.E}
    (h : Supported X u (fun _ k _ => CarrierLegs c j k)) :
    Supported X ((X).θ.boundary.symmetry.mate u) (fun _ k _ => CarrierLegs c j k) := by
  intro n
  filter_upwards [(shellNeg_preserving n).quasiMeasurePreserving.ae (h n),
    vacancyFock_wave_mate (X).F (X).θ.boundary.symmetry u n] with k hk hm σ hσ
  have hu : (X).F.wave n u (-k) σ ≠ 0 := by
    intro hzero
    apply hσ
    rw [hm]
    simp [mateSector, hzero]
  exact (carrierLegs_neg k).mp (hk σ hu)

section Registered

variable {axes : WeightedAxes} {m : ℕ → ℕ} {L : ℝ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    (d : Canonical.BH.HighClock (finalCut F p o) (registeredFactors F p o) L)

/-- Original and positive-added pair tests suffice for the same registered
clock. Reversal gives support on the negative-added piece of the full cut. -/
theorem OnCarrier.ofClock_of_pairs
    (K : ∀ j ≥ d.s.floor, Reversal d j)
    (hOriginal : ∀ j ≥ d.s.floor,
      (ofClock F p o d).CarrierPairSupport F.placement j (Canonical.BH.bandProject d.data j))
    (hAdded : ∀ j (hj : d.s.floor ≤ j),
      (ofClock F p o d).CarrierPairSupport F.placement j (K j hj).positive) :
    (ofClock F p o d).OnCarrier F.placement := by
  intro j hj u
  change d.s.floor ≤ j at hj
  change (d.H j).E at u
  let Z := ofClock F p o d
  let R := K j hj
  let test : ∀ n, ScalarModel.Shell n → Spins n → Prop := fun _ k _ => CarrierLegs c j k
  let S := supportedSpace X test
  let T : Between (d.H j) (X).H := inversePlacedMap Z F.placement.map j
  have hFirst : T (originalJoined d j u) ∈ S :=
    carrier_pulled_of_pairs (hOriginal j hj) u
  have hPositive (w : (d.H j).E) : T (R.positiveJoined w) ∈ S :=
    carrier_pulled_of_pairs (hAdded j hj) w
  have hNegative : T (R.negativeJoined u) ∈ S := by
    have hMate (w : (d.H j).E) :
        T (blockMate d j w) = (X).θ.boundary.symmetry.mate (T w) :=
      inversePlaced_mate d R F.placement.inverse.symmetry.2.2.1 w
    have h := carrier_mate (show Supported X _ test from hPositive (blockMate d j u))
    rw [← hMate] at h
    have hExchange : blockMate d j (R.positiveJoined (blockMate d j u)) = R.negativeJoined u :=
      (R.exchange (blockMate d j u)).trans (congrArg R.negativeJoined (R.involutive u))
    change T (blockMate d j (R.positiveJoined (blockMate d j u))) ∈ S at h
    exact hExchange ▸ h
  have hSum : originalJoined d j u + R.positiveJoined u + R.negativeJoined u = u :=
    DFunLike.congr_fun R.joinedSum u
  change T u ∈ S
  rw [← hSum, map_add, map_add]
  exact S.add_mem (S.add_mem hFirst (hPositive u)) hNegative

end Registered

end QG.Scalar.Integration.RegisteredClockBlocks
