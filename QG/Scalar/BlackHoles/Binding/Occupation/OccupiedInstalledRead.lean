import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReserveProduct
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedWorking

/-! The adjoint read on the installed moving rows. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedInstalledRead.Reserve

open GlobalTableSpectrum (floor)
open OccupiedWorking (reserveWorking)

variable {c : Constants} {x : Realized c} {f : Factors x} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ}
    (D : OccupiedReserve x p n C τ) (K : FixedCompression.Completion D.fixed f)
    (hC : 0 < C) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 2048))

local notation "A₀" => OccupiedReserve.product D K hC hτ

/-- The installed row adjoint is the actual attachment adjoint in the assigned coordinates. -/
theorem adjoint_eq (a : Cell) (v : x.H.E) :
    ((A₀).row a).attach.toContinuousLinearMap.adjoint v =
      D.fromState K hC hτ a
        ((D.attachment a).toContinuousLinearMap.adjoint v) := by
  let J := (D.attachment a).toContinuousLinearMap
  apply ext_inner_left ℂ
  intro u
  obtain ⟨w,rfl⟩ := (D.fromState K hC hτ a).surjective u
  calc
    _ = ⟪((A₀).row a).attach (D.fromState K hC hτ a w), v⟫_ℂ :=
      ((A₀).row a).attach.toContinuousLinearMap.adjoint_inner_right _ v
    _ = ⟪J w,v⟫_ℂ := congrArg (fun t => ⟪t,v⟫_ℂ) (D.attach_fromState K hC hτ a w)
    _ = ⟪w,J.adjoint v⟫_ℂ := (J.adjoint_inner_right w v).symm
    _ = _ := ((D.fromState K hC hτ a).inner_map_map w (J.adjoint v)).symm

/-- The working projection keeps the assigned read exactly on its selected cells. -/
theorem adjoint_working (R : ℝ) (ready : Prop) (side : Bool) (a : Cell) (v : x.H.E) :
    ((A₀).row a).attach.toContinuousLinearMap.adjoint (reserveWorking D R ready side v) =
      if a ∈ OccupiedWorking.cells (floor n) R ready side then
        D.fromState K hC hτ a
          ((D.attachment a).toContinuousLinearMap.adjoint v)
      else 0 := by
  rw [adjoint_eq D K hC hτ, OccupiedWorking.adjoint_working D R ready side a v]
  split_ifs
  · rfl
  · exact map_zero (D.fromState K hC hτ a)

/-- The zero assigned coefficient has zero fibre at every base point. -/
theorem fibre_zero (a : Cell) (d : ℝ) (P : Space3) : ((A₀).row a).product.fibre 0 d P = 0 := by
  rw [map_zero]
  rfl

end QG.Scalar.Binding.OccupiedInstalledRead.Reserve

namespace QG.Scalar.Binding.OccupiedInstalledRead

open GlobalTableSpectrum (floor)
open OccupiedWorking (working)

variable {c : Constants} {x : Realized c} {f : Factors x}
    {b : Radius} {p : Body.Calibration b} {n : ℕ} {C τ : ℝ}

variable
    (D : BindingReserveInputs.Data x p n C τ)
    (K : FixedCompression.Completion D.fixed f)
    (hC : 0 < C) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 2048))

local notation "M₀" => FixedCompression.assignment D.fixed K
local notation "A₀" => MovingReserveInstall.assignedProduct x D.supply D.charts D.enclosure K hC hτ

theorem adjoint_working (R : ℝ) (ready : Prop) (side : Bool) (a : Cell) (v : x.H.E) :
    ((A₀).row a).attach.toContinuousLinearMap.adjoint (working D R ready side v) =
      if a ∈ OccupiedWorking.cells (floor n) R ready side then
        MovingRowSet.fromState (M := M₀) D.supply D.charts a
          ((MovingRowSet.attachment x D.supply a).toContinuousLinearMap.adjoint v)
      else 0 := by
  rw [← OccupiedReserve.original_fromState D K hC hτ]
  exact Reserve.adjoint_working (OccupiedReserve.original D) K hC hτ R ready side a v

theorem adjoint_eq (a : Cell) (v : x.H.E) :
    ((A₀).row a).attach.toContinuousLinearMap.adjoint v =
      MovingRowSet.fromState (M := M₀) D.supply D.charts a
        ((MovingRowSet.attachment x D.supply a).toContinuousLinearMap.adjoint v) :=
  (Reserve.adjoint_eq (OccupiedReserve.original D) K hC hτ a v).trans
    (OccupiedReserve.original_fromState D K hC hτ a _)

end QG.Scalar.Binding.OccupiedInstalledRead
