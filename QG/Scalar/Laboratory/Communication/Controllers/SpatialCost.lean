import QG.Scalar.Laboratory.Communication.Probes.CutPrice
import QG.Scalar.Laboratory.Communication.Probes.SplitFrame
import QG.Scalar.Fields.SplitStress.LabSplitSpatialApplied

/-! Finite-cut prices and applied limits for the spatial entries of a split frame. -/

noncomputable section

open Filter MeasureTheory SchwartzMap
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Fields Canonical.AppliedStress

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {f : Factors x}
    (hf : Assigned x f) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    (Y : fifth x → ℝ → Label → x.H.E) (V : Label → x.H.E)
    (T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E)
    (hVc : Continuous V)
    (hY : ∀ v s z, Graph (x.D.field z).operator (offset x s v.val) (Y v s z))
    (hV : ∀ z, Graph (x.D.field z).operator x.o (V z))
    (hTc : ∀ v, Continuous (fun p : ℝ × Label × Label => T p.1 p.2.1 p.2.2 v))
    (hPair : ∀ s z w (v u : fifth x), ⟪v.val, T s z w u⟫_ℂ = ⟪Y v s z, Y u s w⟫_ℂ)

include hf hx hY hV hPair

/-- The ordinary spatial estimates supply the cut price for each axis pair
on the given frame. -/
theorem spatial_cost (R : Smoothing) (p : SplitFrame) (r : Space3) (i j : Axis) :
    CutPrice (x := x) p.ρ |32 * labSplitOrdinaryJointPrice c R 1|
      |32 * labSplitOrdinaryJointPrice c R p.ρ| |labSplitOrdinaryEnergyPrice c R p.ρ|
      (fun n => labSplitPairCut V T hVc hTc R p.positive p.posDef n r i.succ j.succ) := by
  intro v
  obtain ⟨z, hlim, hcut, hwide, henergy⟩ :=
    labSplitSpatial_applied hf a S b hx hVc hY hV hTc hPair R p.positive p.posDef p.margin r i j v
  have hw : 0 ≤ weight x v := add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨z, hlim, ?_, ?_, ?_⟩
  · intro n
    calc
      _ ≤ labSplitOrdinaryJointPrice c R p.ρ * (32 * weight x v) := hcut n
      _ = (32 * labSplitOrdinaryJointPrice c R p.ρ) * weight x v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) hw
  · intro hrho
    have hwidth : 1 ≤ p.ρ := (by norm_num : (1 : ℝ) ≤ 2).trans hrho
    have hpow : 0 ≤ p.ρ ^ (-3 : ℤ) := zpow_nonneg p.positive.le _
    have hlog : 1 ≤ (1 + Real.log p.ρ) ^ |32 * labSplitOrdinaryJointPrice c R 1| :=
      Real.one_le_rpow (le_add_of_nonneg_right (Real.log_nonneg hwidth)) (abs_nonneg _)
    calc
      ‖z‖ ≤ labSplitOrdinaryJointPrice c R 1 * p.ρ ^ (-3 : ℤ) * (32 * weight x v) :=
        hwide hwidth
      _ = (32 * labSplitOrdinaryJointPrice c R 1) * p.ρ ^ (-3 : ℤ) * weight x v := by ring
      _ ≤ |32 * labSplitOrdinaryJointPrice c R 1| * p.ρ ^ (-3 : ℤ) * weight x v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hpow) hw
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) hpow) hlog) hw
  · intro y hy
    exact (henergy y hy).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg y))

end QG.Scalar.Measurements.Laboratory
