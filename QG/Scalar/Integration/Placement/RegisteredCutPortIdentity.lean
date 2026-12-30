import QG.Scalar.Integration.Placement.RegisteredCutPorts
import QG.Scalar.Integration.Shapes.RegisteredShapeElementaryWalk

/-! The physical rounded ports have the same packets after chart
restriction. The selected live layout has only proof fields. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation
open Canonical.BH.IdleLaw (Live)
open QG.Scalar.Microscopic (LivePartnerLayout physicalPartnerPorts)
open QG.Scalar.Microscopic.PhysicalOpeningFrames (frameHaar frameHaar_uniform)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (StageDesign SignedTail EarlyRoundedDefaults openingPorts partnerFrame)
open ShapeGrid (elementaryPorts)

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

universe u

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {ρ : ℝ} (hs : 0 < ρ) (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius)

local notation "X₀" => (elementaryInputs c).witness

variable {w : ScalarModel.Field (ChartRestriction.cut (finalCut F plan o) hs hr)}
    {f : Factors (ChartRestriction.cut (finalCut F plan o) hs hr)} {J : ℝ} {barrier : Barrier}
    {B : Canonical.BH.System w f J barrier}

private theorem ports_at_cut {s : IdleLaw.Setting} (L : LivePartnerLayout B.clock.s s)
    {d : Mesh s} (price : L.price = d.partner) :
    physicalPartnerPorts X₀ B.H barrier d L.integers (by decide : (0 : ℕ) < 6)
      L.codeBound L.scales (partnerFrame B s) frameHaar_uniform price =
      elementaryPorts (axes := axes) (m := m) F plan o hs hr (H := B.H) (barrier := barrier) (d := d)
        (s := s) (μ := frameHaar) (D := partnerFrame B s) (openingPorts (d := d) B L price) := rfl

private theorem contactPorts_late {s : IdleLaw.Setting} (L : LivePartnerLayout B.clock.s s)
    (N : ℕ) (stage : ℕ → ℕ) (D : ℕ → StageDesign)
    (d : Mesh s) (hd : contactMesh N stage (D 0) D L = d) (price : L.price = d.partner) :
    HEq (contactPorts N stage D L X₀ B.H barrier)
      (elementaryPorts (axes := axes) (m := m) F plan o hs hr (H := B.H) (barrier := barrier)
        (d := d) (s := s) (μ := frameHaar) (D := partnerFrame B s)
        (openingPorts (d := d) B L price)) := by
  subst d
  exact heq_of_eq (ports_at_cut F plan o hs hr (B := B) (d := contactMesh N stage (D 0) D L) L price)

variable {p q : ℝ} {gap δ : ℕ → ℝ} {hm : mesh B.clock.s} {ready : ℕ → ℕ → Prop}
    (S : SignedTail.{u} B p q gap δ hm ready)
    (defaults : EarlyRoundedDefaults S.tail)
    {n : ℕ} (charts : QG.Scalar.Microscopic.PhysicalShapeDyads.Family B n) (copy : Fin n)
    (hf : charts.floor ≤ B.clock.s.floor)

/-- The original ports are the selected ports on every matching cut. -/
theorem contactPorts_installed (key : Live B) (hl : S.tail.floor ≤ key.val.1)
    {σ : Schedule} (L : LivePartnerLayout σ key.val) (same : σ = B.clock.s)
    {H : Harmonics} {A : Barrier} (hH : H = B.H) (hA : A = barrier) :
    HEq (contactPorts S.tail.floor S.tail.stage S.design L X₀ H A)
      (elementaryPorts (axes := axes) (m := m) F plan o hs hr (H := B.H) (barrier := barrier)
        (d := ((S.family defaults charts copy hf).table.atKey key).d)
        (s := key.val) (μ := ((S.family defaults charts copy hf).table.atKey key).frame.μ)
        (D := ((S.family defaults charts copy hf).table.atKey key).partnerFrame)
        ((S.family defaults charts copy hf).table.atKey key).ports) := by
  subst σ H A
  have layout : L = S.tail.layout key hl := by
    cases L
    cases S.tail.layout key hl
    rfl
  rw [layout, S.table_opening defaults charts copy hf key hl]
  have hd : contactMesh S.tail.floor S.tail.stage (S.design 0) S.design (S.tail.layout key hl) =
      (S.design (S.tail.stage key.val.1)).mesh (S.tail.layout key hl) (S.tail.stage key.val.1) :=
    ite_eq_left hl
  exact contactPorts_late F plan o hs hr (B := B) (S.tail.layout key hl) S.tail.floor
    S.tail.stage S.design _ hd (S.tail.select key hl).val.price

end QG.Scalar.Integration.RegisteredEmission
