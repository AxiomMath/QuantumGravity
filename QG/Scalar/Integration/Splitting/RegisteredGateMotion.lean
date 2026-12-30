import QG.Scalar.Integration.Splitting.RegisteredConversionGate
import QG.Scalar.Scattering.Radial.RadialMotionCore

/-! The original conversion gate commutes with the elementary radial motions. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredConversionGate

open ScalarModel ScalarModel.BH Boson Fields Scattering Canonical
open Scattering.RadialRegistration (base)
open private eligible_perm from QG.Scalar.Integration.Splitting.RegisteredConversionGate
open private shellMask_spatiallyEquivariant from QG.Scalar.Scattering.Reserves.PhysicalFibreFreeSymmetry

set_option autoImplicit false

private theorem eligible_isometry (c : Constants) (B price : ℝ) {n : ℕ}
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell n) :
    eligible c B price (R ∘ k) ↔ eligible c B price k := by
  have hFrequency (i : Fin n) : frequency c ((R ∘ k) i) = frequency c (k i) :=
    congrArg (fun r : ℝ => c.length * r) (R.norm_map (k i))
  have hCount : (highLegCount c B).value n (R ∘ k) = (highLegCount c B).value n k := by
    simp only [highLegCount_value]
    exact Finset.sum_congr rfl fun i _ => if_congr (by rw [hFrequency i]) rfl rfl
  have hSquare : outerSmallSquare c B (R ∘ k) = outerSmallSquare c B k := by
    unfold outerSmallSquare
    refine Finset.sum_congr rfl fun i _ => ?_
    exact if_congr (by rw [hFrequency i]) (by rw [hFrequency i]) rfl
  simp only [eligible, hCount, hSquare, hFrequency, iff_self]

/-- The gate is the shell projection of its frequency tests and commutes
with all four motions, including the real-linear mate. -/
theorem gate_motion (c : Constants) (B price : ℝ) (M : RadialMotion) :
    Function.Commute (gate c B price) (M.act (base c)) := by
  let A (n : ℕ) : Set (Shell n) := {k | eligible c B price k}
  have hMeas (n : ℕ) : MeasurableSet (A n) := eligible_measurable c B price n
  have hPerm (n : ℕ) (π : Equiv.Perm (Fin n)) (k : Shell n) :
      k ∘ π ∈ A n ↔ k ∈ A n := eligible_perm c B price π k
  have hGate : gate c B price = CellRegion.shellSetProjection (base c) A hMeas hPerm := by
    apply ContinuousLinearMap.ext
    intro v
    apply completedSectors.ext
    intro n
    filter_upwards [gate_wave c B price n v,
      CellRegion.shellSetProjection_wave (base c) A hMeas hPerm n v] with k hGate hShell
    exact hGate.trans hShell.symm
  rw [hGate]
  exact M.op_commute (shellMask_spatiallyEquivariant (base c) A hMeas hPerm
    (fun R _ k => eligible_isometry c B price R k))

end QG.Scalar.Integration.RegisteredConversionGate
