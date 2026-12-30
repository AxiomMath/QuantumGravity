import QG.Scalar.Integration.SlowRows.RegisteredSlowProduct
import QG.Scalar.Integration.SlowRows.RegisteredSlowContactPrefix
import QG.Scalar.Integration.Splitting.RegisteredGroupFreeInput
import QG.Scalar.Integration.Splitting.RegisteredGroupPackets
import QG.Scalar.Scattering.UpperClock.Operators.FieldTrialCartesianPorts

/-! A single sufficiently large total prefix pays every partition of
a fixed input prefix. No lower count exclusion or energy cut is needed. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)
open private slow_particleCut_count from QG.Scalar.Integration.SlowRows.RegisteredSlowContactPrefix
open private groupInput_spin_reconstruct from QG.Scalar.Integration.Splitting.RegisteredGroupFreeInput
open private fieldTrialScalarInput from QG.Scalar.Scattering.UpperClock.Operators.FieldTrialCartesianPorts
open private fieldSpinCoord_phase from QG.Scalar.Scattering.Products.FieldExcessFamilies

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private theorem slow_packet_action (c : Constants) (out : Bool) (A : Op completedHilbert)
    (d : ℕ) (h : ∀ g k, 2 ≤ g → g < k → k ≤ d →
      FieldAction out (groupProducts c g k) (groupFamilies (base c)) A)
    {k : ℕ} {π : SignedPhasePartition k} (hp : FieldMany π) (i : Spins k) (a : SpinWave k) :
    (fun t => (A * particleCut completedSectors d) ((spinCoord completedSectors k i).adjoint
      (fieldPacketPhase volume c measurable_id π t a))) ∈ fieldClose out (groupFamilies (base c)) := by
  let u (t : ℝ) := (spinCoord completedSectors k i).adjoint
    (fieldPacketPhase volume c measurable_id π t a)
  have hCut (t : ℝ) : particleCut completedSectors d (u t) = if k ≤ d then u t else 0 := by
    have he : orderedCount completedSectors k (u t) = u t := groupSpin_count i _
    simpa only [he] using (slow_particleCut_count completedSectors d k (u t)).2
  change (fun t => A (particleCut completedSectors d (u t))) ∈ _
  obtain ⟨g, hπ, hg, hk⟩ := hp
  by_cases hd : k ≤ d
  · simp only [hCut, ite_eq_left hd]
    exact (h g k hg hk hd).close (groupProducts_packet c out hπ (by omega) i a)
  · simp only [hCut, ite_eq_right hd, map_zero]
    exact (fieldClose out (groupFamilies (base c))).zero_mem

/-- Every genuine split in the first d sectors has fewer than d groups.
The same count window therefore suffices in the two time directions. -/
theorem SlowJoinRule.prefix {c : Constants} {A : Op completedHilbert} {L d : ℕ}
    (h : SlowJoinRule (base c) completedSectors L A) (hL : (d+3)*d+3 ≤ L)
    (hLow : ∀ r u, u ∈ orderedLow completedSectors r → A u ∈ orderedLow completedSectors (r+3))
    (hVac : A completedSectors.vac = 0) (hZero : ∀ u, orderedCount completedSectors 0 (A u) = 0)
    (hFlight : ∀ t u, A (fieldFlight (base c) t u) = fieldFlight (base c) t (A u)) (out : Bool) :
    FieldAction out (fieldFamilies (base c)) (groupFamilies (base c))
      (A * particleCut completedSectors d) := by
  classical
  have act (g k : ℕ) (hg : 2 ≤ g) (hk : g < k) (hd : k ≤ d) :
      FieldAction out (groupProducts c g k) (groupFamilies (base c)) A := by
    apply FieldAction.span
    rintro _ ⟨v, hv, hz, rfl⟩
    have hWindow : (k+3)*g+3 ≤ L := (Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.add_le_add_right hd 3) (hk.le.trans hd)) 3).trans hL
    exact @SlowJoinRule.product c (base c) completedSectors rfl k g L hWindow v hg hv hz A h
      hLow hVac hZero hFlight out
  apply FieldAction.families
  intro k e v
  let u := e.family (base c) v
  let B := A * particleCut completedSectors d
  let Q := fieldClose out (groupFamilies (base c))
  have hSpin (i : Spins k) :
      ∃ a : SignedPhasePartition k → SpinWave k, (∀ π, ¬ FieldMany π → a π = 0) ∧
        ∀ t, spinCoord completedSectors k i (u t) =
          ∑ π, fieldPacketPhase volume c measurable_id π t (a π) :=
    fieldTrialScalarInput (base c) measurable_id (spinCoord completedSectors k i)
      (fun hm he t w => fieldSpinCoord_phase (base c) completedSectors rfl i hm he t w) e v
  choose a ha he using hSpin
  change (fun t => B (u t)) ∈ Q
  rw [show (fun t => B (u t)) = ∑ i, ∑ π, fun t =>
      B ((spinCoord completedSectors k i).adjoint
        (fieldPacketPhase volume c measurable_id π t (a i π))) from by
    funext t
    simp only [Finset.sum_apply]
    conv_lhs => rw [groupInput_spin_reconstruct (u t) (fun _ hm => e.other (base c) v t hm), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he i t, map_sum, map_sum]]
  refine Q.sum_mem fun i _ => Q.sum_mem fun π _ => ?_
  by_cases hp : FieldMany π
  · exact slow_packet_action c out A d act hp i (a i π)
  · simp only [ha i π hp, map_zero]
    exact Q.zero_mem

end QG.Scalar.Integration.RegisteredSplitting
