import QG.Scalar.Dynamics.Radiation.Shifts.ShiftSeries
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompletion
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSecondColumns

/-! A blockwise head transfer retains the multiplier windows at both ends. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement QG.Witness
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open private seed_add_support from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSeedStep
open private dyad_isSelfAdjoint from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSecondColumns

variable {c : Constants}

private theorem head_block_series (R : ShiftRows c) (P : Unitary completedHilbert completedHilbert)
    (head : Op completedHilbert) {enclosure : Op completedHilbert}
    (source target : ℕ → Op completedHilbert) {B₀ : ℝ} (hB : 1 ≤ B₀)
    (hFixed : head * enclosure = head)
    (hSum : ∀ v, HasSum (fun j => source j v) (enclosure v))
    (hBlock : ∀ j, target j * head = head * source j)
    (hSelf : ∀ j, (source j).adjoint = source j)
    (hs : ∀ j v, Supported (base c) (P (source j v)) (R.Window B₀ j))
    (ht : ∀ j v, Supported (base c) (P (target j v)) (R.Window B₀ j)) :
    R.Series (unitaryOp P * head * unitaryOp P.symm) := by
  let F (j : ℕ) : Op completedHilbert :=
    (unitaryOp P).comp ((target j).comp (head.comp (unitaryOp P.symm)))
  refine ⟨B₀, hB, ℕ, id, F, ?_, ?_⟩
  · intro v w
    have hSource := (hSum (P.symm v)).mapL head
    change HasSum (fun j => head (source j (P.symm v))) ((head * enclosure) (P.symm v)) at hSource
    rw [hFixed] at hSource
    have hTarget : HasSum (fun j => target j (head (P.symm v))) (head (P.symm v)) :=
      hSource.congr_fun fun j => DFunLike.congr_fun (hBlock j) (P.symm v)
    change HasSum (fun j => ⟪P (target j (head (P.symm v))),w⟫_ℂ) ⟪P (head (P.symm v)),w⟫_ℂ
    exact (hTarget.mapL (unitaryOp P)).mapL (innerSLFlip ℂ w)
  · intro j v
    refine ⟨ht j (head (P.symm v)), ?_⟩
    have hF : F j = (unitaryOp P).comp (head.comp ((source j).comp (unitaryOp P.symm))) := by
      apply ContinuousLinearMap.ext
      intro w
      change P (target j (head (P.symm w))) = P (head (source j (P.symm w)))
      exact congrArg P (DFunLike.congr_fun (hBlock j) (P.symm w))
    have hAdj : (F j).adjoint =
        (unitaryOp P).comp ((source j).comp (head.adjoint.comp (unitaryOp P.symm))) := by
      rw [hF]
      simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc, hSelf,
        show (unitaryOp P.symm).adjoint = unitaryOp P from P.symm.adjoint_eq_symm,
        show (unitaryOp P).adjoint = unitaryOp P.symm from P.adjoint_eq_symm]
    rw [hAdj]
    exact hs j (head.adjoint (P.symm v))

theorem moving_series (R : ShiftRows c) (D : QG.Scalar.Binding.MovingCompletion.Data completedHilbert)
    (P : Unitary completedHilbert completedHilbert) {B₀ : ℝ} (hB : 1 ≤ B₀)
    (ho : ∀ j v, Supported (base c) (P (D.old.level 0 j v)) (R.Window B₀ j))
    (hl : ∀ j v, Supported (base c) (P (D.late.level 0 j v)) (R.Window B₀ j)) :
    R.Series (unitaryOp P * D.head * unitaryOp P.symm) :=
  head_block_series R P D.head (D.old.level 0) (D.late.level 0) hB
    (QG.Scalar.Binding.BindingCompletion.head_laws D.image D.head D.project D.headNorm).1 D.oldSum D.onBlock
    (fun j => (D.old.projection 0 j).1.star_eq) ho hl

theorem emission_series (R : ShiftRows c)
    {S : QG.Scalar.Microscopic.RadialEmissionBank.PhysicalSources (elementaryInputs c).witness}
    (E : QG.Scalar.Microscopic.RadialEmissionBank.FactorInputs S) (P : Unitary completedHilbert completedHilbert)
    {B₀ : ℝ} (hB : 1 ≤ B₀)
    (hBlock : ∀ j, (QG.Scalar.Microscopic.RadialEmissionBank.physicalLevels S true).level 0 j * E.head =
      E.head * QG.Scalar.Microscopic.PhysicalSecondColumns.dyad E j)
    (hs : ∀ j side v, Supported (base c) (P (E.source.level 0 (j,side) v)) (R.Window B₀ j))
    (ht : ∀ j v, Supported (base c) (P ((QG.Scalar.Microscopic.RadialEmissionBank.physicalLevels S true).level 0 j v))
      (R.Window B₀ j)) :
    R.Series (unitaryOp P * (show Op completedHilbert from E.head) * unitaryOp P.symm) := by
  refine head_block_series R P E.head (QG.Scalar.Microscopic.PhysicalSecondColumns.dyad E)
    ((QG.Scalar.Microscopic.RadialEmissionBank.physicalLevels S true).level 0) hB
    (QG.Scalar.Binding.BindingCompletion.head_laws E.enclosure E.head E.enclosureProjection E.headNorm).1
    E.sourceSum hBlock (fun j => (dyad_isSelfAdjoint (E := E) j).adjoint_eq) ?_ ht
  intro j v
  let level (side : Bool) : Op completedHilbert := E.source.level 0 (j, side)
  change Supported (base c) (P (level true v + level false v)) _
  rw [P.map_add]
  exact seed_add_support (hs j true v) (hs j false v)

end QG.Scalar.Dynamics.Radiation.ShiftRows
