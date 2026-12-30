import QG.Scalar.Integration.Experiments.RegisteredSquareOpening
import QG.Scalar.Integration.Experiments.RegisteredSquareRows
import QG.Scalar.Integration.Experiments.RegisteredSquareOccupied
import QG.Scalar.Integration.Emission.RegisteredSquareAdmitted

/-! The same strict square cutoff is admitted before the choice of
either operating law. In particular the bound applies to the actual
final and stopped words even when the threshold is large. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson Fields
open RegisteredEmission (PhysicalTuples)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

theorem eventually_late_square (c : Constants) (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ N : ℕ in atTop, ∀ {τ C₀ : ℝ}
      {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      {T : QG.Scalar.Binding.PrivateBinding.Table S N} {O : RegisteredReserveInputs (.marked T)}
      (L : Opening O) (H : L.Bounds) (P : PrincipalFactors c)
      {Z : RegisteredClockBlocks}, N ≤ Z.s.floor →
      Z.OnCarrier P.placement → O.Q = Z.Q P.placement.map →
      PhysicalTuples (elementaryInputs c).witness C₀ N L.generators.generators →
      ∀ {v : completedHilbert.E}, SquareCap (elementaryInputs c).witness R v →
        let F := L.family H P
        F.emission.map v = v ∧ F.occupied.map v = v ∧
        F.clockRotation.map.symm v = v ∧ F.binding.map v = v ∧
        finalLateMap F v = v ∧ stoppedLateMap F v = v := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hr.eventually_ge_atTop (80 * R),
    SquareCap.eventually_markedRows c R hR, SquareCap.eventually_occupied R hR,
    RegisteredEmission.eventually_square_admitted R hR] with N hN hRows hOccupied hAdmit
  intro τ C₀ S T O L H P Z floor carrier head tuples v hv F
  obtain ⟨off, hQ⟩ := carrier.square head floor hR hN
  obtain ⟨_, moving, _, binding⟩ := hRows T hv
  have occupied := hOccupied T O hv moving (hQ hv) off
  obtain ⟨emission, clock⟩ := L.square_opening P tuples off hR hN hv (hQ hv)
    (fun d j => hAdmit L.generators tuples d j hv)
  have he : F.emission.map v = v := emission
  have ho : F.occupied.map v = v := occupied
  have hc : F.clockRotation.map.symm v = v := clock
  have hb : F.binding.map v = v := binding
  refine ⟨he, ho, hc, hb, ?_, (congrArg F.binding.map ho).trans hb⟩
  change F.binding.map (F.clockRotation.map.symm (F.occupied.map (F.emission.map v))) = v
  rw [he, ho, hc, hb]

end QG.Scalar.Integration.Marked
