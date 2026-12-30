import QG.Scalar.Integration.Emission.RegisteredPolygonActions
import QG.Scalar.Integration.Emission.RegisteredPolygonTransport
import QG.Scalar.Integration.Emission.RegisteredRadialJoin
import QG.Scalar.Integration.Emission.RegisteredSlotLevels
import QG.Scalar.Integration.Emission.RegisteredTupleSource

/-! Dyadic chains of the physical slots before the choice of either
radial range. The full admissible spans use the original tuple measure. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredEmission.RawCopies

open ScalarModel ScalarModel.BH
open QG.Scalar.Binding (ShiftLevels)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources)
open private lowNumber_eq_zero_of_waves level_annihilates_lowNumber
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly
open private lowNumber_vacuum from QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalLevels

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {IZ : Iso x.H x.H} {C₀ : ℝ} {N : ℕ}
    (D : RawCopies x IZ C₀ N)

def levels : ShiftLevels x.H ℕ :=
  slotLevels IZ D.slots D.slots_apart D.slots_image

theorem level_waves (d j : ℕ) (v : x.H.E) :
    D.levels.level d j v = v ↔ v ∈ closure (Submodule.span ℂ (D.waves d j) : Set x.H.E) := by
  rw [D.slots_span]
  exact slot_fixed_iff IZ D.slots D.slots_apart D.slots_image d j v

theorem level_source (d j : ℕ) (v : (D.levels.level d j).range) :
    v.val ∈ QG.Scalar.Binding.BindingFixedSource.source x ∧
      QG.Scalar.Binding.RowMomentum.cut x (Metric.closedBall 0 (r j / 50)) v.val = v.val := by
  obtain ⟨_, w, rfl⟩ := v
  exact D.tuples.span_source d j ((D.level_waves d j _).mp
    (DFunLike.congr_fun (D.levels.projection d j).2 w))

theorem level_actions : D.levels.PhysicalIntertwining (x := x) := by
  refine slot_actions IZ D.slots D.levels
    (slot_fixed_iff IZ D.slots D.slots_apart D.slots_image)
    (slot_move IZ D.slots D.slots_apart D.slots_image) ?_ D.slots_momentum D.slots_sign
    D.slots_mate D.slots_rotation
  intro d j
  rw [← lowNumber_vacuum (x := x)]
  apply level_annihilates_lowNumber (D.levels.projection d j)
  intro v
  apply lowNumber_eq_zero_of_waves
  intro n hn
  exact QG.Scalar.Binding.BindingFixedSource.wave_zero x
    ⟨_, (D.level_source d j ⟨_, v, rfl⟩).1⟩ (by omega)

private theorem wave_count (d j : ℕ) (u : x.H.E) (hu : u ∈ D.waves d j) :
    Canonical.BodyPlacement.Supported x u (fun n _ _ => 16 ≤ n) := by
  intro n
  filter_upwards [D.tuples.generator_support d j u hu n] with k hk σ hσ
  exact (hk σ hσ).1

variable (S : PhysicalSources x)

/-- The false branch is the physical reserve. Every admitted successor
is the original one on the true branch. -/
def mixed : ShiftLevels x.H (ℕ × Bool) :=
  radialJoin S D.levels D.level_waves D.wave_count

theorem mixed_actions : (D.mixed S).PhysicalIntertwining (x := x) :=
  radialJoin_physicalIntertwining S D.levels D.level_waves D.wave_count D.level_actions

theorem mixed_shift (d j : ℕ) (v : x.H.E) (hv : v ∈ D.slots d j) :
    (D.mixed S).shift v = IZ v := by
  have hv' : D.levels.level d j v = v :=
    (slot_fixed_iff IZ D.slots D.slots_apart D.slots_image d j v).mpr
      (subset_closure (Submodule.subset_span hv))
  exact (radialJoin_shift_on_admitted S D.levels D.level_waves D.wave_count d j hv').trans
    (slot_shift IZ D.slots D.slots_apart D.slots_image d j v hv')

end QG.Scalar.Integration.RegisteredEmission.RawCopies
