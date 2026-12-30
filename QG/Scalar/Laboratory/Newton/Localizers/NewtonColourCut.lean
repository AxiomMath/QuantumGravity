import QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
import QG.Scalar.Scattering.RadialRegistration

/-! Joint energy and number cuts for the Newton colour input. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition
open Scattering.RadialRegistration (base)
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false

set_option maxHeartbeats 1000000 in
/-- The joint cut produces a core vector with the prescribed energy and
number support. The norm lost is bounded by the two separate losses. -/
theorem newton_colour_cut (c : Constants) (a b : ℝ) (n : ℕ) (v : completedHilbert.E) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let N : Spectrum completedHilbert := (base c).F.number
    let w := E.P (Icc a b) (N.P (Iic (n : ℝ)) v)
    w ∈ collisionCore (base c) ∧ finiteCount (base c) n w ∧ E.P (Icc a b) w = w ∧
      ‖w‖ ≤ ‖v‖ ∧ ‖v - w‖ ≤ ‖v - E.P (Icc a b) v‖ + ‖v - N.P (Iic (n : ℝ)) v‖ := by
  intro E N w
  let u := N.P (Iic (n : ℝ)) v
  have hA : MeasurableSet (Icc a b) := measurableSet_Icc
  have hN : MeasurableSet (Iic (n : ℝ)) := measurableSet_Iic
  have hu : finiteCount (base c) n u :=
    outer_projection_of_subset N hN hN Subset.rfl v
  have hw : finiteCount (base c) n w := outer_energy_project_finiteCount hA hu
  have hEnergy : boundedEnergy (base c) b w :=
    outer_projection_of_subset E hA measurableSet_Iic Icc_subset_Iic_self u
  have hFix : E.P (Icc a b) w = w :=
    outer_projection_of_subset E hA hA Subset.rfl u
  have hContract := (fromSpectral E).toEvents.contract hA
  refine ⟨⟨n, b, hEnergy, hw⟩, hw, hFix,
    (hContract u).trans ((fromSpectral N).toEvents.contract hN v), ?_⟩
  calc
    ‖v - w‖ = ‖(v - E.P (Icc a b) v) + E.P (Icc a b) (v - u)‖ := by
      rw [map_sub, sub_add_sub_cancel]
    _ ≤ ‖v - E.P (Icc a b) v‖ + ‖E.P (Icc a b) (v - u)‖ := norm_add_le _ _
    _ ≤ ‖v - E.P (Icc a b) v‖ + ‖v - u‖ := add_le_add le_rfl (hContract (v - u))

/-- Energy projections agree on a vector supported where their sets agree. -/
theorem newton_colour_agree {H : Hilbert} (E : Spectrum H) {I A B : Set ℝ}
    (hI : MeasurableSet I) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : I ∩ A = I ∩ B) {v : H.E} (hv : E.P I v = v) : E.P A v = E.P B v := by
  calc
    E.P A v = E.P A (E.P I v) := congrArg (E.P A) hv.symm
    _ = E.P (A ∩ I) v := (DFunLike.congr_fun (E.inter A I hA hI) v).symm
    _ = E.P (B ∩ I) v := by rw [inter_comm A I, inter_comm B I, h]
    _ = E.P B (E.P I v) := DFunLike.congr_fun (E.inter B I hB hI) v
    _ = E.P B v := congrArg (E.P B) hv

end QG.Scalar.Laboratory
