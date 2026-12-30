import QG.Scalar.Integration.Placement.RegisteredCutPortIdentity
import QG.Scalar.Integration.Shapes.RegisteredShapeTransportColumns
import QG.Scalar.Integration.Placement.RegisteredCutKeys

/-! Recover the original parity columns on the selected registered
mesh at the preselected hard family. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation
open Canonical.BH.IdleLaw (Live)
open QG.Scalar.Microscopic (LivePartnerLayout physicalPartnerFrame)
open QG.Scalar.Microscopic.PhysicalSelectedFilling (StageFilling)
open QG.Scalar.Microscopic.PhysicalOpeningFrames (frameHaar_uniform)
open QG.Scalar.Microscopic.PhysicalSelectedParitySource (MountedColumns Selection parityWidth)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (StageDesign FixedStageEarlyContacts)
open QG.Scalar.Evaporation.TerminalSignedTable (StageTests)
open RegisteredClockBlocks (LineFlights)
open ShapeGrid (Family elementaryPorts exists_cutColumns)
open private mesh_transport from QG.Scalar.Integration.Placement.RegisteredCutKeys

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {ρ : ℝ} (hs : 0 < ρ) (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius)

local notation "X" => ChartRestriction.cut (finalCut F plan o) hs hr
local notation "X₀" => (elementaryInputs c).witness

variable {w : ScalarModel.Field (ChartRestriction.cut (finalCut F plan o) hs hr)}
    {f : Factors (ChartRestriction.cut (finalCut F plan o) hs hr)} {J : ℝ} {barrier : Barrier}
    {sys : Canonical.BH.System w f J barrier} {τ p q maxTime : ℝ}
    {δ : ℕ → ℝ} {hm : mesh sys.clock.s} {ready : ℕ → ℕ → Prop}
    {available : ℕ → StageDesign → ℕ → Prop}
    {W : ∀ k, StageFilling sys QG.Scalar.Binding.radiusCalibration τ k}
    {tests : StageTests.{u} sys available} {hmax₀ : 0 < maxTime}
    (Z : Selection (A := p) (q := q) (δ := δ) (hmesh := hm) (ready := ready) W tests hmax₀)
    {σ : Schedule} {N : ℕ} {P : LineFlights (elementaryInputs c).witness σ}
    {D : ℕ → StageDesign} {stage : ℕ → ℕ} {shell : ℕ → OriginalStage}
    (E : FixedStageEarlyContacts Z.selected.signed 0 (D 0))
    (hτ : τ ∈ Set.Ioc 0 (1/2048))
    (hN : N = σ.floor) (same : σ = sys.clock.s)
    (price : P.stopped = Canonical.BH.IdleLaw.stopped sys)
    (hH : P.H = sys.H) (hF : P.F = barrier)
    (fixed : ∀ k, OriginalStage.mk (W k).rate (W k).count (W k).exteriorRadius
      (W k).bound (Z.fixed k).hard = shell k)
    (design : Z.selected.signed.design = D)
    (first : Z.selected.signed.tail.floor = N)
    (date : Z.selected.signed.tail.stage = stage)

local notation "S" => Z.selected.signed
local notation "C" => contactWidth N stage (D 0) D (fun k => (shell k).count)
local notation "active" => P.active_eq same price
local notation "key[" t "]" =>
  (⟨Subtype.val t, (congrFun (active) (Subtype.val t)) ▸ Subtype.property t⟩ : Live sys)

include hτ hH hF fixed design first date in
/-- Transport the actual selected shell at each key and retain both
body axis functions. The original levels need no second selection. -/
theorem installed_contactColumns (R : Family P.active 1 N)
    (L : ∀ t : P.Live, LivePartnerLayout σ t.val)
    (M : ∀ t : P.Live, (shell (stage t.val.1)).Mounted QG.Scalar.Binding.radiusCalibration
      (contactPorts N stage D (L t) X₀ P.H P.F) τ (stage t.val.1) ((C) t.val.1))
    (assigned : Assigned X f) :
    let charts := R.onSystem (active)
    let hf : charts.floor ≤ sys.clock.s.floor := hN.le.trans_eq (congrArg Schedule.floor same)
    ∃ cols : ∀ k, MountedColumns Z E.defaults charts 0 hf assigned k, ∀ t : P.Live,
      HEq (cols key[t]).bodyInputs.bodies.axis (M t).mount.axes.axis ∧
      HEq (cols key[t]).bodyInputs.partner.axis (M t).mount.axes.partner.axis := by
  intro charts hf
  let inv (k : Live sys) : P.Live := ⟨k.val, (congrFun (active) k.val).symm ▸ k.property⟩
  have atKey (l : Live sys) :
      ∃ U : MountedColumns Z E.defaults charts 0 hf assigned l,
        HEq U.bodyInputs.bodies.axis (M (inv l)).mount.axes.axis ∧
        HEq U.bodyInputs.partner.axis (M (inv l)).mount.axes.partner.axis := by
    let t := inv l
    let k := (S).tail.stage l.val.1
    let O := ((S).family E.defaults charts 0 hf).table.atKey l
    have hl : (S).tail.floor ≤ l.val.1 :=
      first.le.trans (hN.le.trans_eq (congrArg Schedule.floor same) |>.trans l.property.1.1)
    have hd : contactMesh N stage (D 0) D (L t) = O.d := by
      have eq : contactMesh N stage (D 0) D (L t) =
          contactMesh (S).tail.floor (S).tail.stage (D 0) (S).design (L t) := by
        rw [first, date, design]
      exact eq.trans ((mesh_transport same (L t) _ _ _ _).trans
        (contactMesh_eq charts 0 hf E l (same ▸ L t)))
    have hD : HEq (physicalPartnerFrame (s := l.val) frameHaar_uniform P.H) O.partnerFrame := by
      rw [hH]
      rfl
    have hp : HEq (contactPorts N stage D (L t) X₀ P.H P.F)
        (elementaryPorts F plan o hs hr (H := sys.H) (barrier := barrier)
          (d := O.d) (D := O.partnerFrame) O.ports) := by
      rw [← first, ← date, ← design]
      exact contactPorts_installed F plan o hs hr (S) E.defaults charts 0 hf l hl (L t) same hH hF
    have hi : stage t.val.1 = k := congrFun date.symm l.val.1
    have hA := (congrArg shell hi).trans (fixed k).symm
    have hc : (C) t.val.1 = parityWidth (W k) ((S).design k) := by
      rw [contactWidth, ite_eq_left (hN.le.trans (P.floor t)), ← design, hi,
        congrArg OriginalStage.count (fixed k).symm]
    exact exists_cutColumns F plan o hs hr Z E.defaults charts 0 hf assigned hτ l hd rfl
      hD hH hF hp hi (congrArg OriginalStage.rate hA) (congrArg OriginalStage.count hA)
      (congrArg OriginalStage.exteriorRadius hA) (congrArg OriginalStage.bound hA)
      (congrArg OriginalStage.hard hA) hc (M t).levels (M t).mount (M t).compression
  choose cols hcols using atKey
  exact ⟨cols, fun t => hcols key[t]⟩

end QG.Scalar.Integration.RegisteredEmission
