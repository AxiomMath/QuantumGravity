import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationarySameArmGram
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighFillingGram
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyTravelCut

/-! The same-arm Gram for the assembled stationary body axes. -/

noncomputable section

open QG.ScalarModel hiding axis
open QG.ScalarModel.BH Set
open scoped InnerProductSpace
open QG.Canonical.BH.IdleLaw (Bodies Feed Live)

namespace QG.Scalar.Microscopic.PhysicalStationaryBodyGram

open PhysicalStationaryOpening (Family)
open PhysicalStationaryPackedInsertion (SameArmGram)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalHighFillingGram (OpeningColumns partner_axis_restore_inner_eq_zero_of_axes assemble_large_filling)
open PhysicalFillingOpening (HighLevel FillingAxes)
open private axis high_ne_zero from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalBodyAxes

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b}
  (A : Family B) (key : Live B) (G : Feed p (A.table.atKey key))

local notation "O" => A.table.atKey key

/-- The same opening, assembly and witnessed filling digits supply all
same-arm tests at a dyad at least 25, on the whole original recoil law. -/
theorem sameArmGram_of_axes {τ C Cf : ℝ}
    (Q : FillingAxes p O τ Cf)
    (hRestore : ∀ {i i' : HighLevel key.val} {j : Fin (IdleLaw.dimension (O).d i.1)}
      {j' : Fin (IdleLaw.dimension (O).d i'.1)}, (i, j.val) ≠ (i', j'.val) → ∀ X X' : Space3,
      ⟪IdleLaw.restore x 0 X (Q.column i j), IdleLaw.restore x 0 X' (Q.column i' j')⟫_ℂ = 0)
    (U : PhysicalBodyAxes.LargeAxes O p τ C)
    (hf : Assigned x f) (hr : 1 < C ∧ τ ∈ Ioc 0 (1 / 2048))
    (hBodies : G.bodies = PhysicalLowBodyRotation.bodies O U hf hr)
    (hFilling : ∀ m hh j, (U.large m hh).filling j = Q.column ⟨m,hh⟩ j)
    (geo : PhysicalLargeBodyOpening.Geometry (s := key.val) τ C Cf)
    (hw : Windows key.val G.bodies.C) (hj : 25 ≤ key.val.1) :
    SameArmGram A key G := by
  have hτ : G.bodies.τ = τ := congrArg (fun V => V.τ) hBodies
  have hC : G.bodies.C = C := congrArg (fun V => V.C) hBodies
  have ⟨hTravel,hBand⟩ := PhysicalHighBodyTravelCut.atKey A key G hj hw
  refine PhysicalStationarySameArmGram.sameArmGram A key G hw ?low hTravel hBand ?high
  case low =>
    intro m j hm hl
    rw [hBodies]
    change axis (PhysicalLowBodyRotation.lowAxes B.H key.val x) U m j = _
    rw [axis, ite_eq_right hm.ne', dite_eq_right (not_lt_of_ge hl)]
    rfl
  case high =>
    intro m m' j j' hh hh' hne l l' X X'
    let W := PhysicalLowBodyRotation.bodies O U hf hr
    have hW (V : Bodies p O) (h : V = W) :
        let Q' : FillingAxes p O V.τ Cf :=
          (congrArg (fun P : Bodies p O => P.τ) h).symm ▸ Q
        ∀ q hq hq' i, (V.large q hq hq').filling i = Q'.column ⟨q,hq'⟩ i := by
      subst V
      dsimp only
      intro q hq hq' i
      exact (assemble_large_filling _ U hf hr q hq hq' i).trans (hFilling q hq' i)
    let Q' : FillingAxes p O G.bodies.τ Cf := hτ.symm ▸ Q
    have hgeo : PhysicalLargeBodyOpening.Geometry (s := key.val) G.bodies.τ G.bodies.C Cf := by
      rw [hτ, hC]
      exact geo
    have hQ' : ∀ {i i' : HighLevel key.val} {j : Fin (IdleLaw.dimension (O).d i.1)}
        {j' : Fin (IdleLaw.dimension (O).d i'.1)}, (i, j.val) ≠ (i', j'.val) → ∀ X X' : Space3,
        ⟪IdleLaw.restore x 0 X (Q'.column i j), IdleLaw.restore x 0 X' (Q'.column i' j')⟫_ℂ = 0 := by
      generalize hτ.symm = he at Q'
      cases he
      exact hRestore
    exact partner_axis_restore_inner_eq_zero_of_axes G Q' hQ' hgeo (hW G.bodies hBodies)
      (Nat.pos_of_ne_zero (high_ne_zero hh)) (Nat.pos_of_ne_zero (high_ne_zero hh'))
      hh hh' j j' hne l l' X X'

/-- The same opening, assembly and witnessed filling digits supply all
same-arm tests at a dyad at least 25, on the whole original recoil law. -/
theorem sameArmGram {τ C Cf : ℝ}
    (Q : OpeningColumns (p := p) O τ Cf) (U : PhysicalBodyAxes.LargeAxes O p τ C)
    (hf : Assigned x f) (hr : 1 < C ∧ τ ∈ Ioc 0 (1 / 2048))
    (hBodies : G.bodies = PhysicalLowBodyRotation.bodies O U hf hr)
    (hFilling : ∀ m hh j, (U.large m hh).filling j = Q.axes.column ⟨m,hh⟩ j)
    (geo : PhysicalLargeBodyOpening.Geometry (s := key.val) τ C Cf)
    (hw : Windows key.val G.bodies.C) (hj : 25 ≤ key.val.1) :
    SameArmGram A key G :=
  sameArmGram_of_axes A key G Q.axes (fun h X X' => Q.restore_inner_eq_zero h X X')
    U hf hr hBodies hFilling geo hw hj

end QG.Scalar.Microscopic.PhysicalStationaryBodyGram
