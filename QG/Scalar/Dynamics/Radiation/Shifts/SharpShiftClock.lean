import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftWindows
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockFactor

/-! The two multiplier faces of the conjugated physical clock. -/

noncomputable section

open ContinuousLinearMap
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness
open QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open private seed_add_support from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSeedStep

theorem Enclosures.clock {c : Constants} {R : ShiftRows c}
    {S : QG.Scalar.Microscopic.RadialEmissionBank.PhysicalSources (elementaryInputs c).witness}
    {E : QG.Scalar.Microscopic.RadialEmissionBank.FactorInputs S} {f : Factors (elementaryInputs c).witness}
    (A : QG.Scalar.Microscopic.PhysicalClockFactor.Inputs E f) (P : Unitary completedHilbert completedHilbert)
    {B : ℝ} (hB : 1 ≤ B)
    (hQ : ∀ j v, Supported (base c) (P (QG.Scalar.Microscopic.PhysicalClockFactor.Q A j v)) (R.Window B j))
    (hI : ∀ j v, Supported (base c) (P (QG.Scalar.Microscopic.PhysicalClockFactor.image A j v)) (R.Window B j)) :
    R.Enclosures ((P.symm.trans (QG.Scalar.Microscopic.PhysicalClockFactor.unitary A)).trans P) := by
  let C := QG.Scalar.Microscopic.PhysicalClockFactor.blocks A
  let U : Unitary completedHilbert completedHilbert := QG.Scalar.Microscopic.PhysicalClockFactor.unitary A
  let Q (j : ℕ) : Op completedHilbert := (C.block j).activeProjection
  let D : Op completedHilbert := unitaryOp U - 1
  let F (j : ℕ) : Op completedHilbert :=
    (unitaryOp P).comp ((D.comp (Q j)).comp (unitaryOp P.symm))
  have hActive (j : ℕ) (v : completedHilbert.E) :
      Supported (base c) (P (Q j v)) (R.Window B j) := by
    let u : completedHilbert.E := QG.Scalar.Microscopic.PhysicalClockFactor.Q A j v
    let w : completedHilbert.E := QG.Scalar.Microscopic.PhysicalClockFactor.image A j ((QG.Scalar.Microscopic.PhysicalClockFactor.image A j).adjoint v)
    change Supported (base c) (P (u + w)) (R.Window B j)
    rw [P.map_add]
    exact seed_add_support (hQ j v) (hI j _)
  have hRest (v : completedHilbert.E) (hv : ∀ j, Q j v = 0) : U v = v :=
    C.unitary_rest v (fun j => ((C.block j).active_zero_iff v).mp (hv j))
  have hCorrection (j : ℕ) (v : completedHilbert.E) : Q j (D (Q j v)) = D (Q j v) := by
    have hUnitary : Q j (U (Q j v)) = U (Q j v) := by
      let T : Op completedHilbert := (C.block j).operator
      have hBlock : U (Q j v) = T (Q j v) :=
        (C.unitary_block j ⟨v, rfl⟩).trans ((C.block j).unitary_apply (Q j v))
      rw [hBlock]
      exact (C.block j).active_operator v ((C.block j).image.adjoint v)
    have hIdem : Q j (Q j v) = Q j v :=
      DFunLike.congr_fun (C.block j).activeProjection_project.isIdempotentElem.eq v
    change Q j (U (Q j v) - Q j v) = U (Q j v) - Q j v
    rw [map_sub, hUnitary, hIdem]
  refine ⟨B, hB, F, ?_, ?_⟩
  · intro v w
    have hSum := (C.correctionSum U hRest (P.symm v)).mapL (unitaryOp P)
    change HasSum (fun j => F j v) (P (U (P.symm v) - P.symm v)) at hSum
    rw [P.map_sub, P.apply_symm_apply] at hSum
    change HasSum (fun j => ⟪F j v,w⟫_ℂ) ⟪P (U (P.symm v)) - v,w⟫_ℂ
    simpa only [innerSL_apply_apply, inner_conj_symm] using
      Complex.hasSum_conj'.mpr ((innerSL ℂ w).hasSum hSum)
  · intro j v
    constructor
    · change Supported (base c) (P (D (Q j (P.symm v)))) (R.Window B j)
      rw [← hCorrection j (P.symm v)]
      exact hActive j _
    · have hQAdj : (Q j).adjoint = Q j :=
        (C.block j).activeProjection_project.isSelfAdjoint.adjoint_eq
      have hPAdj : (unitaryOp P).adjoint = unitaryOp P.symm := P.adjoint_eq_symm
      have hPSymmAdj : (unitaryOp P.symm).adjoint = unitaryOp P := P.symm.adjoint_eq_symm
      simp only [F, adjoint_comp, hPAdj, hPSymmAdj, hQAdj, comp_apply]
      exact hActive j _

end QG.Scalar.Dynamics.Radiation.ShiftRows
