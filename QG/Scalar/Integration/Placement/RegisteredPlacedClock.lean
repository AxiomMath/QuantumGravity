import QG.Scalar.Integration.Placement.RegisteredPlacedBlocks
import QG.Scalar.Integration.Emission.RegisteredEmissionGrowth
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockFactor

/-! Volume V · Moments. For the clock correction the whole active projection has linear
price on both sides of the placed inverse. This includes the emitted image of the complete
signed second column. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Integration.CutGrowth

open ScalarModel
open ScalarModel.BH QG.Scalar.Binding.MovingShiftGraph
open QG.Scalar.Microscopic.PhysicalClockFactor (Inputs Q blocks image image_apply unitary)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels)
open private radial from QG.Scalar.Integration.Emission.RegisteredEmissionGrowth
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {S : PhysicalSources x} {M : FactorInputs S}
    {f : Factors x} (A : Inputs M f)

private def active_band (V : Unitary x.H x.H)
    (h : HeadBand x (fun j v => V (Q A j v)) r)
    (fix : ∀ j v, V ((physicalLevels S true).level 0 j v) = (physicalLevels S true).level 0 j v) :
    HeadBand x (fun j v => V (((blocks A).block j).activeProjection v)) r where
  lower := min h.lower 8
  upper := max h.upper 17
  lower_pos := lt_min h.lower_pos (by norm_num)
  lower_le_upper := (min_le_left _ _).trans (h.lower_le_upper.trans (le_max_left _ _))
  fixes j v := by
    have hm : 0 < c.mass := mass_pos
    have hr := zero_le_one.trans (r_one_le j)
    let I := kineticBand c (min h.lower 8) (max h.upper 17) (r j)
    have hq : x.F.energy.P I (V (Q A j v)) = V (Q A j v) := by
      apply widen measurableSet_Icc measurableSet_Icc _ (h.fixes j v)
      exact Icc_subset_Icc
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hm.le) hr)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hm.le) hr)
    have hi (w : x.H.E) : x.F.energy.P I (V (image A j w)) = V (image A j w) := by
      rw [image_apply, ← A.targetHead j w, fix]
      have hb := radial S true j 0 (M.head ((A.defect j).second w))
      rw [mul_comm 8 c.mass, mul_comm 17 c.mass] at hb
      apply widen measurableSet_Icc measurableSet_Icc _ hb
      exact Icc_subset_Icc
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hm.le) hr)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hm.le) hr)
    change x.F.energy.P I (V (Q A j v + image A j ((image A j).adjoint v))) =
      V (Q A j v + image A j ((image A j).adjoint v))
    rw [map_add, map_add, hq, hi]

theorem clock_placed (V : Unitary x.H x.H)
    (original : HeadBand x (fun j v => Q A j v) r)
    (input : HeadBand x (fun j v => V (Q A j v)) r)
    (fix : ∀ j v, V ((physicalLevels S true).level 0 j v) = (physicalLevels S true).level 0 j v) :
    CutGrowth x.F.energy ((unitaryOp (unitary A) - 1) * unitaryOp V.symm) 1 := by
  let B := blocks A
  let P j := (B.block j).activeProjection
  let out := active_band A (LinearIsometryEquiv.refl ℂ _) original (fun _ _ => rfl)
  have outside (v : x.H.E) (h : ∀ j, P j v = 0) : B.unitary v = v :=
    B.unitary_rest v (fun j => ((B.block j).active_zero_iff v).mp (h j))
  refine placed (unitaryOp B.unitary - 1) V P
    (fun j => (B.block j).activeProjection_project.isSelfAdjoint)
    (B.correctionSum B.unitary outside) zero_le_one (active_band A V input fix)
    ⟨out.lower, out.upper, out.lower_pos, out.lower_le_upper, ?_⟩
  intro j v
  have hmem : P j (B.unitary (P j v)) = B.unitary (P j v) := by
    rw [show B.unitary (P j v) = (B.block j).unitary (P j v) from B.unitary_block j ⟨v, rfl⟩,
      (B.block j).unitary_apply]
    exact (B.block j).active_operator v ((B.block j).image.adjoint v)
  rw [Real.rpow_one]
  let I := kineticBand c out.lower out.upper (r j)
  have hp (u : x.H.E) : x.F.energy.P I (P j u) = P j u := out.fixes j u
  have hu := hp (B.unitary (P j v))
  rw [hmem] at hu
  change x.F.energy.P I (B.unitary (P j v) - P j v) = B.unitary (P j v) - P j v
  rw [map_sub, hu, hp]

end QG.Scalar.Integration.CutGrowth
