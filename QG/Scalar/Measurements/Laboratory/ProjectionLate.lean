import QG.Scalar.Measurements.Laboratory.ProjectionOccupied
import QG.Scalar.Measurements.Laboratory.ProjectionBinding
import QG.Scalar.Measurements.Laboratory.ProjectionEmission
import QG.Scalar.Integration.Experiments.RegisteredMarkedFamily

/-! Both high fractions are used on the entire ordinary multiplier.
One reserve floor works simultaneously for every source projection,
both programme orientations and all later choices of the marked maps. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.BH Boson QG.Scalar.Integration
open Scattering.RadialRegistration (base)
open QG.Scalar.Binding.OccupiedHard (HardFraction)
open RegisteredEmission (PhysicalTuples)
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- The support test needed by the four changes of `sp:III:installation`. Only the upper
and lower fraction bounds on already constructed rows and the copy prescription enter. -/
def LabFixes (c : Constants) (C : ℝ) (N : ℕ) : Prop :=
  ∀ {τ : ℝ} {S : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S N} {O : RegisteredReserveInputs (.marked T)}
    (L : Marked.Opening O) (H : L.Bounds) (P : PrincipalFactors c),
    (∀ i v, HardFraction (base c) (1/20) (O.Q i v)) →
    PhysicalTuples (base c) C N L.generators.generators →
    ∀ {j : ℕ}, 2 ≤ j → ∀ {D : Lab.Labels (base c) j} {Z : Op completedHilbert},
      Lab.projection D Z → ∀ v,
      let F := L.family H P
      F.emission.map (Z v) = Z v ∧ F.occupied.map (Z v) = Z v ∧
        F.clockRotation.map (Z v) = Z v ∧ F.binding.map (Z v) = Z v

private theorem occupied_fixes {c : Constants} {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.OccupiedReserve (base c) QG.Scalar.Binding.radiusCalibration n C τ}
    (O : RegisteredReserveInputs D) (v : (base c).H.E)
    (hClean : QG.Scalar.Binding.MovingCompatibility.NoScalarVacancyWaves (base c) v)
    (hMove : D.fixed.moving v = 0) (hQ : ∀ i, O.Q i v = 0) :
    O.occupied.map v = v := by
  have hMap : O.occupied.map = QG.Scalar.Binding.OccupiedColumn.Reserve.occupy D O.analyse O.budget
      O.heads O.actions O.covariance O.lateApart := rfl
  have hRaw := @laboratory_occupied c (base c) n C τ D O.analyse O.budget O.Q
    O.heads O.actions O.covariance O.lateApart v hClean hMove hQ
  exact (congrArg (fun U : Unitary (base c).H (base c).H => U v) hMap).trans hRaw

theorem eventually_labFixes (c : Constants) (C : ℝ) :
    ∀ᶠ N in atTop, LabFixes c C N := by
  filter_upwards [eventually_projection_binding c, eventually_laboratory_emission C]
    with N hBind hEmit
  intro τ S T O L H P hHead hTuples j hj D Z hZ v
  have hClean := projection_noVacancy hZ v
  have hQ (i : ℕ) : O.Q i (Z v) = 0 := by
    exact apply_eq_zero_of_inner (x := base c) (P := O.Q i) (O.heads.project i).1
      (fun w => projection_apart_of_hard hj hZ (hHead i w) v)
  obtain ⟨hBinding, hMove⟩ := hBind T hj hZ v
  have hOccupied := occupied_fixes O (Z v) hClean hMove hQ
  have hEmission := hEmit (x := base c) L.generators hTuples (v := Z v)
    hClean (projection_hard hj hZ v)
  have hClockHead (i : ℕ) : QG.Scalar.Microscopic.PhysicalClockFactor.Q (L.clock P) i (Z v) = 0 := by
    exact (congrArg (fun A : Op (base c).H => A (Z v)) (L.heads P i).1).trans (hQ i)
  have hClock := laboratory_clock (x := base c) (v := Z v) hClean (L.clock P) hClockHead
  obtain ⟨_, _, hBindingMap, hOccupiedMap, hEmissionMap, hClockMap⟩ := L.family_maps H P
  let eval (U : Unitary completedHilbert completedHilbert) := U (Z v)
  exact ⟨(congrArg eval hEmissionMap).trans hEmission,
    (congrArg eval hOccupiedMap).trans hOccupied,
    (congrArg eval hClockMap).trans hClock,
    (congrArg eval hBindingMap).trans hBinding⟩

end QG.Scalar.Measurements.Laboratory
