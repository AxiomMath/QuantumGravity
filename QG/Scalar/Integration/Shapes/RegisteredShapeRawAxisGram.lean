import QG.Canonical.BlackHoles.PartnerBody
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighFillingGram

/-! The restored filling Gram for the original raw stored body axes. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Scalar.Microscopic
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open PhysicalLargeBodyProduct (Inputs column product)
open private high_level_pos from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {b : Radius} {p : Body.Calibration b} {μ : Measure Mat3}
  {d : Mesh s} {D : PartnerFrame.Data s μ} {τ C Cf : ℝ}
  {axis : ∀ m, Fin (dimension d m) → x.H.E}
  {large : ∀ m, 0 < m → threshold s < mass s m →
    BodyPlacement.Large x p s d.partner (mass s m) τ C (axis m)}

/-- The physical product transfers the cross-translation Gram of two distinct
high filling columns to all pairs of carried labels on their stored axes. -/
theorem raw_partner_axis_restore_inner_eq_zero_of_filling
    (W : PartnerBody.Data x p d D τ C axis large)
    (geo : PhysicalLargeBodyOpening.Geometry (s := s) τ C Cf)
    (hFill : ∀ m (hm : 0 < m) (hh : threshold s < mass s m) (j : Fin (dimension d m)),
      BodyPlacement.Filling x p (mass s m) τ Cf ((large m hm hh).filling j))
    (hRestore : ∀ {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
      (hh : threshold s < mass s m) (hh' : threshold s < mass s m')
      (j : Fin (dimension d m)) (j' : Fin (dimension d m')),
      (m, j.val) ≠ (m', j'.val) → ∀ X X' : Space3,
      ⟪restore x 0 X ((large m hm hh).filling j),
        restore x 0 X' ((large m' hm' hh').filling j')⟫_ℂ = 0)
    {m m' : ℕ} (j : Fin (dimension d m)) (j' : Fin (dimension d m'))
    (hh : threshold s < mass s m) (hh' : threshold s < mass s m')
    (hne : (m, j.val) ≠ (m', j'.val)) (l l' : D.Index) (X X' : Space3) :
    ⟪restore x 0 X (W.axis m j l), restore x 0 X' (W.axis m' j' l')⟫_ℂ = 0 := by
  let input (m : ℕ) (hm : 0 < m) (hh : threshold s < mass s m) (l : D.Index) :
      Inputs (x := x) p s d.partner (mass s m) τ C Cf (dimension d m) :=
    { filling := (large m hm hh).filling
      hard := (large m hm hh).hard
      partner := fun _ => W.partner m l
      filled := hFill m hm hh
      phased := (large m hm hh).phased
      stored := fun _ => W.stored m hm hh l
      separation := geo.separation ⟨m, hh⟩
      room := geo.room ⟨m, hh⟩ }
  have eq_column (m : ℕ) (hm : 0 < m) (hh : threshold s < mass s m)
      (j : Fin (dimension d m)) (l : D.Index) :
      W.axis m j l = column (input m hm hh l) j := by
    apply BandFockProduct.eq_of_coherent
    intro a ha
    exact (W.product m hm hh j l a ha).trans (product (input m hm hh l) j a ha).symm
  have hm := high_level_pos hh
  have hm' := high_level_pos hh'
  rw [eq_column m hm hh j l, eq_column m' hm' hh' j' l',
    PhysicalHighFillingGram.body_column_restore_inner _ _ (geo.soft_hard ⟨m, hh⟩ ⟨m', hh'⟩)
      (geo.soft_hard ⟨m', hh'⟩ ⟨m, hh⟩)]
  change ⟪restore x 0 X ((large m hm hh).filling j),
    restore x 0 X' ((large m' hm' hh').filling j')⟫_ℂ * _ * _ = 0
  rw [hRestore hm hm' hh hh' j j' hne X X', zero_mul, zero_mul]

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
