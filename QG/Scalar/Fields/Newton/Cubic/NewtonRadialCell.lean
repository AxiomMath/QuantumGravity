import QG.Canonical.RadialProduct
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression

/-! The fitted upper cells of the radial product after removing the initial pulse. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Canonical

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {pack : Packets x}
  {collision : CollisionData} {F : Factors x}

/-- The pulse-cancelled radial map intertwines the fitted and ordinary
upper-cell projections. -/
theorem newton_radial_fitted_cell (R : RadialProduct.Data pack collision F)
    (j : ℕ) (v : x.H.E) :
    let U := R.pulse.apply.symm.trans F.radial
    U (UpperClock.fittedCell (x := x) R.upper.fit.flat R.M j v) =
      RadialDelay.cellProjection x R.M j (U v) := by
  let P := RadialDelay.cellProjection x R.M j
  let I := UpperClock.cellEvent c R.M j
  have hI : MeasurableSet I := UpperClock.cellEvent_measurable c R.M j
  have hOutside : I ⊆ (Ioo 0 (c.mass * R.M.B))ᶜ := by
    have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
    have hEdge : R.M.B ≤ R.M.edge j := by
      rw [← R.M.first]
      exact R.M.ordered.monotone (Nat.zero_le j)
    intro e he
    change e / c.mass ∈ R.M.cell j at he
    have hB : c.mass * R.M.B ≤ e := by
      rw [mul_comm]
      exact (le_div_iff₀ hMass).mp (hEdge.trans he.1)
    exact fun hLower => hLower.2.not_ge hB
  have hComplement (w : x.H.E) : x.F.energy.P (Ioo 0 (c.mass * R.M.B))ᶜ (P w) = P w := by
    have hInter := x.F.energy.inter (Ioo 0 (c.mass * R.M.B))ᶜ I measurableSet_Ioo.compl hI
    rw [inter_eq_right.mpr hOutside] at hInter
    exact DFunLike.congr_fun hInter.symm w
  have hFixed (w : x.H.E) : R.low.apply (P w) = P w := by
    have h := R.lowOutside (P w)
    dsimp only at h
    rw [hComplement w] at h
    change R.low.insert.run 1 (R.low.shift.run 1 (P w)) = P w
    rw [h.1, h.2]
  have hLow (w : x.H.E) : R.low.apply (P w) = P (R.low.apply w) := by
    have hAdj : P.adjoint = P := (UpperClock.cellProjection_selfAdjoint x R.M j).star_eq
    rw [hFixed w]
    apply ext_inner_left ℂ
    intro u
    rw [← P.adjoint_inner_left, ← P.adjoint_inner_left, hAdj]
    calc
      ⟪P u, w⟫_ℂ = ⟪R.low.apply (P u), R.low.apply w⟫_ℂ :=
        (R.low.apply.inner_map_map _ _).symm
      _ = _ := by rw [hFixed u]
  have hSwap (w : x.H.E) : R.upper.frame.swap (P w) = P (R.upper.frame.swap w) :=
    DFunLike.congr_fun (R.upper.frame.cells j).2.2.2.eq w
  have hInsert (w : x.H.E) : R.upper.insert.run 1 (P w) = P (R.upper.insert.run 1 w) :=
    DFunLike.congr_fun (R.upper.cells j).eq w
  simp only [LinearIsometryEquiv.trans_apply, R.product, LinearIsometryEquiv.apply_symm_apply]
  rw [R.upper.fit.matching, hLow, hSwap, hInsert]

end QG.Scalar.Fields
