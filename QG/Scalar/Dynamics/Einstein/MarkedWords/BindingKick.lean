import QG.Scalar.Dynamics.Einstein.MarkedWords.HighKick

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Witness Boson Recognition QG.Spectral Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Identity placement fixes every column and bounds each required
power graph with constant one. -/
theorem kickPlacement_identity {c : Constants} {F : FactorFamily (elementaryBoundary c)}
    (h : F.placement.map = LinearIsometryEquiv.refl ℂ completedHilbert.E)
    (R : Radiation.ShiftRows c) : R.KickPlacement F := by
  refine Radiation.ShiftRows.KickPlacement.of_orders ?_ ?_ ?_
  · intro v _
    rw [h]
    exact Eq.refl v
  · intro t _
    rw [h]
    refine ⟨1, zero_le_one, ?_⟩
    intro v _ w hw
    exact ⟨w, hw, by rw [one_mul]⟩
  · intro t ε _ hε
    rw [h]
    refine ⟨1, zero_le_one, ?_⟩
    intro v _ w hw
    obtain ⟨z, hz, hNorm⟩ := powerMono (freeOrbit (base c).F c.quantum).positive
      (le_add_of_nonneg_right hε.le) hw
    exact ⟨z, hz, by simpa only [one_mul] using hNorm⟩

end QG.Scalar.Dynamics.Einstein
