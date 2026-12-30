import QG.Scalar.Integration.Placement.RegisteredMovingGrowth
import QG.Scalar.Integration.Placement.RegisteredInverseStep

/-! Cut the input in the placed coordinates and the output in the
original coordinates. The adjoint moves the whole right projection,
including its unused ranges, before the strong sum is estimated. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Integration.CutGrowth

open ScalarModel
open ScalarModel.BH QG.Scalar.Binding.MovingShiftGraph
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private old_eq late_eq from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalInstallation

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {α : ℝ}

theorem placed (T : Op x.H) (V : Unitary x.H x.H) (P : ℕ → Op x.H)
    (hP : ∀ j, IsSelfAdjoint (P j)) (hSum : ∀ v, HasSum (fun j => T (P j v)) (T v))
    (ha : 0 ≤ α)
    (input : HeadBand x (fun j v => V (P j v)) r)
    (output : HeadBand x (fun j v => T (P j v)) (fun j => r j ^ α)) :
    CutGrowth x.F.energy (T * unitaryOp V.symm) α := by
  let a := c.mass * input.lower
  let b := c.mass * output.upper
  have hm : 0 < c.mass := mass_pos
  have hl : 0 < a := mul_pos hm input.lower_pos
  have hu : 0 ≤ b := mul_nonneg hm.le (output.lower_pos.le.trans output.lower_le_upper)
  have hC : 1 ≤ 1 + b / a ^ α := le_add_of_nonneg_right (by positivity)
  refine of_sum (fun j => T * P j * unitaryOp V.symm)
    (fun v => hSum (V.symm v)) hC ?_
  intro j t _ v hv
  have hi : x.F.energy.P (kineticBand c input.lower input.upper (r j)) *
      (unitaryOp V * P j) = unitaryOp V * P j := ContinuousLinearMap.ext (input.fixes j)
  have hs := congrArg star hi
  have hV : star (unitaryOp V) = unitaryOp V.symm := V.adjoint_eq_symm
  have hI : MeasurableSet (kineticBand c input.lower input.upper (r j)) := measurableSet_Icc
  rw [star_mul, star_mul, (hP j).star_eq, hV, (x.F.energy.symm _ hI).star_eq] at hs
  have hin : T * P j * unitaryOp V.symm * x.F.energy.P
      (kineticBand c input.lower input.upper (r j)) = T * P j * unitaryOp V.symm := by
    rw [mul_assoc T, mul_assoc T, hs]
  have ho : x.F.energy.P (kineticBand c output.lower output.upper (r j ^ α)) *
      (T * P j) = T * P j := ContinuousLinearMap.ext (output.fixes j)
  have hout := congrArg (· * unitaryOp V.symm) ho
  rw [mul_assoc (x.F.energy.P _)] at hout
  have hr := zero_le_one.trans (r_one_le j)
  exact sublevel_block (zero_le_one.trans hC) ha (mul_nonneg hl.le hr)
    (ratio hl hu hr ha) hin hout v hv

/-- The reverse occupied head sees the placed late band and pays the
old weight for its entire output, including the radial defect. -/
theorem moving_placed {b : Radius} {p : Body.Calibration b} {P Q : ℕ → Op x.H}
    {lower : ℕ → ℝ} (M : QG.Scalar.Binding.MovingPhysicalInstallation.Data p P Q lower)
    (V : Unitary x.H x.H)
    (old : HeadBand x (fun j v => P j v) oldWeight)
    (late : HeadBand x (fun j v => V (Q j v)) r) :
    CutGrowth x.F.energy (M.completion.head.adjoint * unitaryOp V.symm) (5 / 3) := by
  let D := M.completion
  let H := QG.Scalar.Binding.MovingCompletion.completion D
  have h₀ : D.head.adjoint * (D.head * D.head.adjoint) = D.head.adjoint := by
    have hs : D.head.adjoint * D.head = D.image := H.source
    have hf : D.head * D.image = D.head := H.headFixed
    rw [← mul_assoc, hs]
    simpa only [← star_eq_adjoint, star_mul, D.project.isSelfAdjoint.star_eq] using
      congrArg star hf
  refine placed D.head.adjoint V (D.late.level 0)
    (fun j => (D.late.projection 0 j).1) ?_ (by norm_num)
    ⟨late.lower, late.upper, late.lower_pos, late.lower_le_upper, ?_⟩
    ⟨old.lower, old.upper, old.lower_pos, old.lower_le_upper, ?_⟩
  · intro v
    have hh := (D.lateSum v).mapL D.head.adjoint
    change HasSum _ ((D.head.adjoint * (D.head * D.head.adjoint)) v) at hh
    rwa [h₀] at hh
  · intro j v
    rw [show D.late.level 0 j = Q j from late_eq M j]
    exact late.fixes j v
  · intro j v
    have he : D.head.adjoint * D.late.level 0 j = D.old.level 0 j * D.head.adjoint := by
      simpa only [← star_eq_adjoint, star_mul, (D.late.projection 0 j).1.star_eq,
        (D.old.projection 0 j).1.star_eq] using congrArg star (D.onBlock j)
    rw [show D.head.adjoint (D.late.level 0 j v) = D.old.level 0 j (D.head.adjoint v) from
      DFunLike.congr_fun he v, show D.old.level 0 j = P j from old_eq M j]
    exact old.fixes j (D.head.adjoint v)

end QG.Scalar.Integration.CutGrowth
