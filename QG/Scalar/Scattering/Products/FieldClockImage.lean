import QG.Canonical.BlackHoles.ClockChart

/-! Placement of the clock image in the emission target and exclusion of the old image. -/

noncomputable section

open ContinuousLinearMap
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.BH.IdleLaw (Placement Table)
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p} {T : Table B}

/-- The placed clock image at a dyad is fixed by that dyad's target head. -/
theorem fieldClockImage_target (D : Placement M T) (j : ℕ) (v : x.H.E) :
    D.shifts.target.level 0 j (D.I j v) = D.I j v := by
  let P (side : Bool) := D.shifts.source.level 0 (j,side)
  let z := D.root j v
  have hClock : P true (D.A j v) = D.A j v := DFunLike.congr_fun (D.shifts.clockHead j) v
  have hInitial : (D.D₀ j).adjoint * D.D₀ j = D.Q j := (D.place j).2.2.2.2.1
  have hQ : D.Q j (D.Q j z) = D.Q j z := DFunLike.congr_fun (D.late j).2 z
  have hKer : z - D.Q j z ∈ ((D.D₀ j).adjoint ∘L D.D₀ j).ker := by
    rw [show (D.D₀ j).adjoint ∘L D.D₀ j = D.Q j from hInitial]
    change D.Q j (z - D.Q j z) = 0
    rw [map_sub, hQ, sub_self]
  rw [ContinuousLinearMap.ker_adjoint_comp_self] at hKer
  change D.D₀ j (z - D.Q j z) = 0 at hKer
  have hDefect : P false (D.D₀ j z) = D.D₀ j z := by
    rw [show P false = D.D₀ j * (D.D₀ j).adjoint from D.shifts.defectHead j]
    change D.D₀ j (((D.D₀ j).adjoint * D.D₀ j) z) = D.D₀ j z
    rw [hInitial]
    rw [map_sub, sub_eq_zero] at hKer
    exact hKer.symm
  have hCross (s : Bool) : P s * P (!s) = 0 :=
    D.shifts.source.apart (i := (0,j,s)) (j := (0,j,!s)) (by cases s <;> simp)
  have hClockDefect : P true (D.D₀ j z) = 0 := by
    rw [← hDefect]
    exact DFunLike.congr_fun (hCross true) _
  have hDefectClock : P false (D.A j v) = 0 := by
    rw [← hClock]
    exact DFunLike.congr_fun (hCross false) _
  have hSource : (P true + P false) (D.second j v) = D.second j v := by
    rw [(D.complete j v).1]
    change (P true + P false) (D.A j v + D.D₀ j z) = D.A j v + D.D₀ j z
    simp only [add_apply, map_add, hClock, hDefect, hClockDefect, hDefectClock, add_zero, zero_add]
  have hTarget : D.shifts.target.level 0 j (f.emission (D.second j v)) =
      f.emission (D.second j v) := by
    rw [D.shifts.targetHead j]
    change f.emission ((P true + P false) (f.emission.symm (f.emission (D.second j v)))) = _
    rw [f.emission.symm_apply_apply, hSource]
  have hOccupied := (D.shifts.earlier f.occupied (by simp) 0 j (f.emission (D.second j v))).2
  rw [hTarget] at hOccupied
  rw [D.image, hOccupied]
  exact hTarget

/-- If the emission fixed space is orthogonal to the target levels, so is
the original occupied image of every late clock projection. -/
theorem fieldClockTarget_apart (D : Placement M T)
    (hfix : ∀ v : x.H.E, f.emission v = v → ∀ k j, D.shifts.target.level k j v = 0)
    (i k j : ℕ) : D.shifts.target.level k j * D.Q i = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  let Y := D.shifts.target.level k j
  let u := f.occupied.symm (D.Q i v)
  have hu : Y u = 0 := hfix u (D.originalImage i v) k j
  have hOcc (a : x.H.E) : f.occupied (Y a) = Y a := (D.shifts.earlier f.occupied (by simp) k j a).2
  have hSelf : Y.adjoint = Y := (D.shifts.target.projection k j).1.adjoint_eq
  change Y (D.Q i v) = 0
  apply ext_inner_left ℂ
  intro a
  calc
    ⟪a, Y (D.Q i v)⟫_ℂ = ⟪Y a, D.Q i v⟫_ℂ := by rw [← Y.adjoint_inner_right, hSelf]
    _ = ⟪f.occupied (Y a), f.occupied u⟫_ℂ := by
      rw [hOcc, show f.occupied u = D.Q i v from f.occupied.apply_symm_apply _]
    _ = ⟪Y a, u⟫_ℂ := f.occupied.inner_map_map _ _
    _ = ⟪a, 0⟫_ℂ := by rw [← Y.adjoint_inner_right, hSelf, hu]

end QG.Scalar.Scattering
