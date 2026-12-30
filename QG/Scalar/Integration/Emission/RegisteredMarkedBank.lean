import QG.Scalar.Integration.Emission.RegisteredEmissionSources
import QG.Scalar.Integration.Experiments.RegisteredMarkedColumns
import QG.Scalar.Integration.Emission.RegisteredPolygonLevels

/-! The two physical ranges for the marked completion. Start with the
whole head, then use the exact two-branch dyad for the second source. -/

noncomputable section
open Set MeasureTheory

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Witness Boson
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels)
open QG.Scalar.Microscopic.PhysicalSecondColumns (dyad dyadLevel)
open QG.Scalar.Microscopic.OpeningOccupiedRestrictions (AdmittedEnclosure)
open RegisteredEmission (PolygonCopies RawCopies)
open private occupiedBall_subset from QG.Scalar.Integration.Emission.RegisteredEmissionSources

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants}

/-- The true branch is replaced by the full mixed range in the next
step. Both radii initially admit all of the inverse-placed clock. -/
def RegisteredReserveInputs.initialSources {N : ℕ} {C τ : ℝ}
    {T : QG.Scalar.Binding.OccupiedReserve (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration N C τ}
    (O : RegisteredReserveInputs T) : PhysicalSources (elementaryInputs c).witness where
  source i :=
    { space := (O.Q i.2).range
      positiveNumber := O.heads.positiveNumber i.2
      recoil := fun v => QG.Scalar.Microscopic.momentumCut_of_subset Metric.isOpen_ball.measurableSet
        Metric.isOpen_ball.measurableSet (occupiedBall_subset i) (O.heads.recoil i.2 v)
      momentum := O.heads.momentum i.2
      sign := O.heads.sign i.2
      mate := O.heads.mate i.2
      rotation := O.heads.rotation i.2 }
  closed i := ContinuousLinearMap.IsIdempotentElem.isClosed_range (O.heads.project i.2).2

namespace RegisteredEmission.RawCopies

variable {x : Realized c} {IZ : Iso x.H x.H} {C₀ : ℝ} {N : ℕ}
    (D : RawCopies x IZ C₀ N) (S : PhysicalSources x)

/-- The 8r reserve uses S, and the 16r bank uses the full initial dyad. -/
def bank : Σ R : PhysicalSources x, FactorInputs R :=
  registeredEmissionSources S (D.mixed S) (D.mixed_actions S) (fun _ _ => rfl)
    (fun j v hv => (D.level_source 0 j ⟨v, hv⟩).1)
    (fun j v => (D.level_source 0 j v).2)

theorem bank_spec :
    let R := D.bank S
    (∀ j, (R.1.source (false, j)).space = (S.source (false, j)).space) ∧
    (∀ j, (R.1.source (true, j)).space = (dyadLevel (D.mixed S) 0 j).range) ∧
    R.2.source = D.mixed S ∧
    ∀ j, (physicalLevels R.1 true).level 0 j * R.2.head = R.2.head * dyad R.2 j :=
  registeredEmissionSources_spec S (D.mixed S) (D.mixed_actions S) (fun _ _ => rfl)
    (fun j v hv => (D.level_source 0 j ⟨v, hv⟩).1)
    (fun j v => (D.level_source 0 j v).2)

def enclosure : AdmittedEnclosure (D.bank S).2 where
  generators := D.waves
  enclosure := D.level_waves
  support := D.tuples.generator_support

/-- Keep every shape, residual field and generator while replacing IZ
by the physical two-branch shift at the same slot. -/
def polygon : PolygonCopies (D.enclosure S) C₀ N where
  Key := D.Key
  s := D.s
  μ := D.μ
  shape _ := QG.Scalar.Microscopic.PhysicalPolygonMirror.shape
  chart := D.chart
  packed := D.packed
  mesh := D.mesh
  shapes := D.shapes
  initial := D.initial
  τ := D.τ
  C := D.C
  copies := D.withShift (D.mixed S).shift (D.mixed_shift S)
  ordered := D.ordered
  distinct _ _ _ h _ hu _ hv := D.off_key h hu hv
  generators _ _ := rfl
  floor := D.floor
  band := D.band
  entry := D.entry
  price := D.price
  small := D.small

end RegisteredEmission.RawCopies
end QG.Scalar.Integration
