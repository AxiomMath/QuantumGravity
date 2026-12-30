import QG.Scalar.Scattering.FieldRegisteredFit

/-! Marked limits of the ordered columns on the calibrated cut. -/

noncomputable section
open scoped ContDiff
namespace QG.Scalar.Scattering.RadialRegistration.Selection
open ScalarModel Witness Boson QG.Approximation Canonical Fields

variable {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ} {A : CollisionData}
    (S : Selection c A) (F : FactorFamily (elementaryBoundary c))
    (plan : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert)
local notation "X" => QG.Scalar.Integration.finalCut F plan o
local notation "f" => QG.Scalar.Integration.registeredFactors F plan o
local notation "V" => physicalReserveData S.core.fullSignedRealization S.blocks
  (trialPhysicalLogCutoff c) S.reserve

set_option maxHeartbeats 1800000 in
/-- The selected fit supplies all six comparison factors in the marked
wave estimate. The splitting rotation is the same one used for the
residues and their ordered columns. -/
theorem registeredFieldLimits {U : UpperClock.Data S.design V}
    (he : U.fit = S.fit) (hfit : FittedFieldAction S.fit)
    (hF : F.radial = factor S.core (S.bounds U he))
    {N : ℕ} (C : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {window : SplittingWindows N c} (hd : 25 ≤ window.d)
    {Z Q : Unitary completedHilbert completedHilbert}
    (hrot : window.Rotation C R ρ completedSectors Z)
    {p : Packets X} {W : RadialDelay.Windows} {start : ℝ}
    (h : Calibrated p A f W start) (hLow : QG.Scalar.Integration.LowSectorIdentities F)
    (hpl : ∀ v, finiteCount X 2 v → F.placement.map v = v)
    (hV : F.regular.map = Z.trans Q) (hQ : ∀ v, finiteCount X 1 v → Q v = v)
    (hesc : FieldCutEscape X (fieldPlacement f))
    (hfree : CellFrame.decaysOnFree X (unitaryOp (H := (X).H) Q - 1))
    (hreg : ∀ out, FieldAction out (fieldFamilies X) (fieldFamilies X) (unitaryOp Q))
    {w : Field X} {z : Residues p f w} {M : Ends z} {T : Op (X).H}
    (hvac : z.vacuum = fun j g => (X).J (cutMark (lateShear c) completedSectors whiteBasis j g))
    (hT : OrderedVertex completedSectors (lateShear c) T)
    (hm : OrderedColumns completedSectors T M) :
    AnnularFieldLimits M ∧ FieldWaves M := by
  have ha : Assigned X f := (F.finalLaws.registeredAssignment plan o f rfl rfl).1.2.2
  have hact := SplittingWindows.Rotation.fieldGroupAction (x := X)
    completedSectors rfl C R hρ hρ₀ hρ₁ hd hrot
  have ho := S.registeredFieldOuter F plan o (S.bounds U he) he hfit hF Q hreg
  have hExp := hm.fieldExpansion hT whiteBasis rfl ha (QG.Scalar.Integration.registeredSupports F plan o hLow)
    hpl hvac h.generator h.ends hV hQ hesc (fun n _ => hact n) hfree ho
  exact ⟨hExp.limits hm, hExp.waves hm h.generator h.complete⟩

end QG.Scalar.Scattering.RadialRegistration.Selection
