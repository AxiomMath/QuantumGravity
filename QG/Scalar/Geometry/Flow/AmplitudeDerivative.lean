import QG.Scalar.Geometry.Flow.AmplitudeCurve

noncomputable section
open QG.ScalarModel QG.Canonical.BH.RegularFlow Set

namespace QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

/-- The physical amplitude of the Hamiltonian velocity exists for every
order-two gradient, without an infrared assumption on the gradient itself. -/
theorem amplitude_velocity (c : Constants) {g : Amp} (hg : X 2 g) :
    Amplitude (toAmp c (vectorField g)) := by
  let u := vectorField g
  have hu : X 0 u := vectorField_X0 hg
  have hd (s : ℝ) : HasDerivAt (coordinates 0 ∘ fun t : ℝ => t • u)
      (coordinates 0 u) s := by
    have h := (hasDerivAt_id s).smul_const (coordinates 0 u)
    simp only [id_eq, one_smul] at h
    exact h.congr_of_eventuallyEq (.of_forall fun t => coordinates_smul t hu)
  have h := (amplitude_of_velocity_bound c (a := 0) (b := 1)
    (f := fun t : ℝ => t • u) (g := fun _ => g) (M := xNorm 2 g)
    (fun t _ => x_smul t hu) (fun _ _ => ⟨hg, le_rfl⟩) (fun t _ => hd t)
    1 0 ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩).1
  simpa only [one_smul, zero_smul, sub_zero, u] using h

end QG.Scalar.Geometry.Dirichlet
