import QG.Scalar.Measurements.Laboratory.SwapWindows
import QG.Scalar.Scattering.Transport.FieldCutLevels

/-! The field cut action passes from the exchanged ranges to the swap displacement. -/

noncomputable section
open ContinuousLinearMap

namespace QG.Scalar.Measurements.Laboratory.ElementaryPlan.Swap

open ScalarModel Boson Scattering
open Scattering.RadialRegistration (base)
open private away from QG.Scalar.Measurements.Laboratory.SwapWindows

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

/-- Cut action on the source sum and the exchanged source sum gives cut
action on the displacement of the full involution. -/
theorem escape {c : Constants} {P Q : ℕ → JointPrice} {Y : ElementaryPlan c P Q}
    {U : Unitary completedHilbert completedHilbert} (h : Y.Swap U)
    (hS : FieldCutAction (base c) (fieldCutLevelSum Y.cut))
    (hI : FieldCutAction (base c) (unitaryOp U * fieldCutLevelSum Y.cut)) :
    FieldCutAction (base c) (unitaryOp U - (1 : Op completedHilbert)) := by
  let P₀ := fieldCutLevelSum Y.cut
  have hRecover (j : ℕ) (v : completedHilbert.E) : Y.cut j (P₀ v) = Y.cut j v :=
    DFunLike.congr_fun (fieldCutLevelSum_recover Y.cut j (Y.project j)) v
  have hAway (j : ℕ) (v : completedHilbert.E) : Y.cut j (U (P₀ v)) = 0 := by
    have hSum : HasSum (fun k => Y.cut j (U (Y.cut k v))) (Y.cut j (U (P₀ v))) :=
      ((fieldCutLevelSum_hasSum Y.cut Y.project (fun _ _ hj => Y.disjoint _ _ hj) v).mapL
        (unitaryOp U)).mapL (Y.cut j)
    exact hSum.unique (hasSum_zero.congr_fun fun k => away h j k v)
  let D := unitaryOp U * P₀ - P₀
  have hDisp : unitaryOp U - 1 = D - D * unitaryOp U := by
    apply ContinuousLinearMap.ext
    intro v
    let w := v - P₀ v - U (P₀ (U v))
    have hw (j : ℕ) : Y.cut j w = 0 := by
      simp only [w, map_sub, hRecover, hAway, sub_self]
    have hUw (j : ℕ) : Y.cut j (U w) = 0 := by
      simp only [w, map_sub, h.involutive, hAway, hRecover, sub_zero, sub_self]
    have hFixed : U v - U (P₀ v) - P₀ (U v) = v - P₀ v - U (P₀ (U v)) := by
      simpa only [w, map_sub, h.involutive] using h.fixes w hw hUw
    change U v - v = (U (P₀ v) - P₀ v) - (U (P₀ (U v)) - P₀ (U v))
    calc
      U v - v = (U v - U (P₀ v) - P₀ (U v)) - v + U (P₀ v) + P₀ (U v) := by abel
      _ = _ := by rw [hFixed]; abel
  have hD : FieldCutAction (base c) D := hI.sub hS
  exact (congrArg (FieldCutAction (base c)) hDisp).mpr (hD.sub (hD.mul (unitaryOp U)))

end QG.Scalar.Measurements.Laboratory.ElementaryPlan.Swap
