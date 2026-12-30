import QG.Scalar.Measurements.Laboratory.MotionFactor
import QG.Scalar.Measurements.Laboratory.SwapOrders

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredImpulse

open ScalarModel ScalarModel.Lab Boson QG.Scalar.Measurements.Laboratory
open Canonical.RadialDelay (UpperMesh)
open Scattering.RadialRegistration (base)
open private ElementaryPlan.Swap.window from QG.Scalar.Measurements.Laboratory.SwapWindows
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false

/-- The laboratory exchange fixes the free-energy subspace up to the
physical mass, below the windows of all its source and target columns. -/
theorem exchange {c : Constants} {P Q : ℕ → JointPrice} {mesh : UpperMesh}
    (lab : ElementaryPlan c P Q) (bins : ∀ j, lab.start ≤ j → Bins mesh j) :
    ∀ v : completedHilbert.E, boundedEnergy (base c) c.mass v → (lab.factor bins).map v = v := by
  intro v hv
  let E : Spectrum completedHilbert := (base c).F.energy
  let window (j : ℕ) := Icc (c.mass * baseMass j / 2) (2 * c.mass * baseMass j)
  change E.P (Iic c.mass) v = v at hv
  have hOrth (j : ℕ) (w : completedHilbert.E) (hw : E.P (window j) w = w) :
      ⟪w, v⟫_ℂ = 0 := by
    have hBase : 4780 ≤ baseMass j := by
      unfold baseMass
      linarith only [QG.Scalar.Laboratory.one_le_carrier j]
    have hLower : c.mass < c.mass * baseMass j / 2 := by
      rw [mul_div_assoc]
      simpa only [mul_one] using
        mul_lt_mul_of_pos_left (show 1 < baseMass j / 2 by linarith only [hBase]) mass_pos
    have hDisjoint : window j ∩ Iic c.mass = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => (not_le_of_gt hLower) (h.1.1.trans h.2)
    have hMeas : MeasurableSet (window j) := measurableSet_Icc
    have hCut := DFunLike.congr_fun (E.inter (window j) (Iic c.mass) hMeas measurableSet_Iic).symm v
    rw [mul_apply_eq_comp, hv, hDisjoint] at hCut
    have hZero : E.P (window j) v = 0 :=
      hCut.trans ((Recognition.lawZero E MeasurableSet.empty v).mp measure_empty)
    calc
      _ = ⟪E.P (window j) w, v⟫_ℂ := by rw [hw]
      _ = ⟪w, E.P (window j) v⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, (E.symm _ hMeas).adjoint_eq]
      _ = 0 := by rw [hZero, inner_zero_right]
  have hSwap := lab.motion_swap bins
  exact hSwap.fixes_of_orthogonal v
    (fun j _ w => hOrth j _ (ElementaryPlan.Swap.window hSwap j w).1)
    (fun j w => hOrth j _ (ElementaryPlan.Swap.window hSwap j w).2)

end QG.Scalar.Integration.RegisteredImpulse
