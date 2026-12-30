import QG.Scalar.Integration.Shapes.RegisteredShapePlacement
import QG.Scalar.BlackHoles.Binding.Vacancies.Radius
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours

/-! The complex Gram of physical placements is independent of the
copy depth on the original charts. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical.PolygonView
open Canonical.BH.IdleLaw (polygonMeasure)
open Canonical.EmissionSpace (Residual Placed signed)
open QG.Scalar.Microscopic.PhysicalOpeningFrames (frameHaar frameHaar_uniform)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (Windows)
open private placed_unique from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

variable {c : Constants}

/-- A signed elementary input at a fixed setting. The residual can be
any allowed Fock-valued function of frame and carrier momentum. -/
structure SlotIndex (x : Realized c) {s : ScalarModel.BH.IdleLaw.Setting}
    (p : Packed s) (d : Mesh s) (initial : ℕ) (τ C : ℝ) where
  residual : Mat3 × Space3 → x.H.E
  allowed : Residual x QG.Scalar.Binding.radiusCalibration s frameHaar initial d.partner τ C residual
  slot : ScalarModel.BH.IdleLaw.Slot
  signs : Canonical.PartnerFrame.Signs
  key : Fin p.n
  reverse : Bool

namespace Family

variable {active : ScalarModel.BH.IdleLaw.Setting → Prop} {n first : ℕ}
    (D : Family active n first) (q : Fin n)
    (floor : ∀ t : {s // active s}, first ≤ t.val.1) (t : {s // active s})
    {x : Realized c} {d : Mesh t.val} {initial : ℕ} {τ C : ℝ}

local notation "A" => D.chart q floor t
local notation "p" => D.packed q floor t
local notation "Input" => SlotIndex x p d initial τ C

variable (hw : Windows t.val C)

include hw in
/-- Produce the Fock vector and the underlying L² coefficient for
the literal signed shape on the original Haar chart. -/
theorem tensor (M : Shapes A p) (i : Input) :
    let : IsProbabilityMeasure frameHaar := frameHaar_uniform.1
    let wave := signed M d i.slot i.signs i.key i.reverse
    ∃ (v : x.H.E) (U : Lp x.H.E 2 (polygonMeasure frameHaar)),
      (⇑U =ᵐ[polygonMeasure frameHaar] fun y : QG.Scalar.Microscopic.PhysicalPolygonRead.Base =>
        wave y.2.2.1 y.2.2.2 • i.residual (y.1, y.2.1)) ∧
      Column x A i.slot U v ∧ Placed x A wave i.residual v := by
  let : IsProbabilityMeasure frameHaar := frameHaar_uniform.1
  obtain ⟨pole, sets, jac, tt, band, _⟩ := D.geometry q floor t x
  obtain ⟨key, supp⟩ := D.key_laws q floor t i.key
  exact exists_placed d hw frameHaar_uniform pole sets jac tt band M
    i.slot i.signs i.key i.reverse key supp i.residual i.allowed

def vector (M : Shapes A p) (i : Input) : x.H.E :=
  (D.tensor q floor t hw M i).choose

theorem vector_placed (M : Shapes A p) (i : Input) :
    Placed x A (signed M d i.slot i.signs i.key i.reverse) i.residual
      (D.vector q floor t hw M i) :=
  (D.tensor q floor t hw M i).choose_spec.choose_spec.2.2

include hw in
theorem eq_vector (M : Shapes A p) (i : Input) {v : x.H.E}
    (hv : Placed x A (signed M d i.slot i.signs i.key i.reverse) i.residual v) :
    v = D.vector q floor t hw M i :=
  placed_unique (D.geometry q floor t x).2.2.2.2.2 hv (D.vector_placed q floor t hw M i)

/-- The Fock synthesis preserves all mixed inner products as one
changes the shape packets together, including the two reversals. -/
theorem vector_gram (M N : Shapes A p) (i j : Input) :
    ⟪D.vector q floor t hw M i, D.vector q floor t hw M j⟫_ℂ =
      ⟪D.vector q floor t hw N i, D.vector q floor t hw N j⟫_ℂ := by
  let : IsProbabilityMeasure frameHaar := frameHaar_uniform.1
  obtain ⟨pole, _, jac, _⟩ := D.geometry q floor t x
  obtain ⟨U, hU, cU, _⟩ := (D.tensor q floor t hw M i).choose_spec
  obtain ⟨V, hV, cV, _⟩ := (D.tensor q floor t hw M j).choose_spec
  obtain ⟨U', hU', cU', _⟩ := (D.tensor q floor t hw N i).choose_spec
  obtain ⟨V', hV', cV', _⟩ := (D.tensor q floor t hw N j).choose_spec
  exact (column_inner x A jac pole cU cV).trans
    ((tensor_gram (H := x.H) M N d i.slot j.slot i.signs j.signs i.key j.key
      i.reverse j.reverse i.residual j.residual hU hV hU' hV').trans
        (column_inner x A jac pole cU' cV').symm)

end Family
end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
