import QG.Scalar.Dynamics.Radiation.Shifts.ShiftSeries
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingShiftGraphBounds

/-! The corrections at each chain depth have the same multiplier enclosure
in both orientations. -/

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

open private sourceSum coordinates coordinate_eq total mem_complement_iff
  from QG.Scalar.BlackHoles.Binding.Vacancies.Shift
open private seed_add_support from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSeedStep

variable {c : Constants}

theorem chain_series (R : ShiftRows c) {ι : Type} (A : QG.Scalar.Binding.ShiftLevels completedHilbert ι)
    (P : Unitary completedHilbert completedHilbert) (idx : ι → ℕ)
    {B₀ : ℝ} (hB : 1 ≤ B₀)
    (h : ∀ d i v, Supported (base c) (P (A.level d i v)) (R.Window B₀ (idx i))) :
    R.Series (unitaryOp P * (A.shift.toContinuousLinearMap - 1) * unitaryOp P.symm) := by
  let C : Op completedHilbert := A.shift.toContinuousLinearMap - 1
  let F (p : ℕ × ι) : Op completedHilbert :=
    (unitaryOp P).comp (C.comp ((A.level p.1 p.2).comp (unitaryOp P.symm)))
  refine ⟨B₀, hB, ℕ × ι, fun p => idx p.2, F, ?_, ?_⟩
  · intro v w
    let u := P.symm v
    have hSum : HasSum (fun p : ℕ × ι => C (A.level p.1 p.2 u)) (C u) := by
      have hAll := (sourceSum A u).mapL C
      have hRestrict := (Option.some_injective _).hasSum_iff
        (f := fun p => C ((coordinates A u p).val)) (a := C u) ?_
      · exact (hRestrict.mpr hAll).congr_fun fun p => congrArg C (coordinate_eq A u p).symm
      · rintro (none | p) hp
        · let z := (coordinates A u none).val
          have hz : z ∈ (total A)ᗮ := (coordinates A u none).property
          change A.shift z - z = 0
          rw [A.shift_identityOutside z ((mem_complement_iff A z).mp hz), sub_self]
        · exact (hp ⟨p, rfl⟩).elim
    change HasSum (fun p : ℕ × ι => ⟪P (C (A.level p.1 p.2 u)), w⟫_ℂ) ⟪P (C u), w⟫_ℂ
    exact (hSum.mapL (unitaryOp P)).mapL (innerSLFlip ℂ w)
  · rintro ⟨d, i⟩ v
    constructor
    · let w : completedHilbert.E := P.symm v
      let z : (A.level d i).toLinearMap.range := ⟨A.level d i w, ⟨w,rfl⟩⟩
      obtain ⟨u, hu⟩ := (A.successor d i z).property
      have hNext : Supported (base c) (P (A.shift (A.level d i w))) (R.Window B₀ (idx i)) := by
        change Supported (base c) (P (A.shift (z : completedHilbert.E))) _
        rw [A.shift_successor, ← hu]
        exact h (d+1) i u
      change Supported (base c) (P (A.shift (A.level d i w) - A.level d i w)) _
      rw [map_sub, sub_eq_add_neg]
      exact seed_add_support hNext (by simpa only [map_neg] using h d i (-w))
    · have hAdj : (F (d,i)).adjoint =
          (unitaryOp P).comp ((A.level d i).comp (C.adjoint.comp (unitaryOp P.symm))) := by
        simp only [F, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
          show (unitaryOp P.symm).adjoint = unitaryOp P from P.symm.adjoint_eq_symm,
          show (unitaryOp P).adjoint = unitaryOp P.symm from P.adjoint_eq_symm,
          show (A.level d i).adjoint = A.level d i from (A.projection d i).1.star_eq]
      rw [hAdj]
      exact h d i (C.adjoint (P.symm v))

end QG.Scalar.Dynamics.Radiation.ShiftRows
