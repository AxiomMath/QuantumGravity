import QG.Scalar.Scattering.Transport.FieldPhysicalColour
import QG.Scalar.Scattering.Transport.FieldTransport
import QG.Scalar.Scattering.Products.OrderedInstalled

/-! Marked waves on the same calibrated registration after the two
physical splitting colours. -/

noncomputable section
open Filter
open scoped Topology ContDiff
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Boson Witness Canonical LogMass QG.Approximation Fields

/-- The installed rotation supplies the action on every tuple length.
The remaining comparisons are the five placements, the free asymptote
of the outer factor and transport of the excess through the two final maps. -/
theorem splitting_fieldLimits {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∃ d₀ : ℕ, 25 ≤ d₀ ∧ ∀ window : SplittingWindows N c, d₀ ≤ window.d →
      (∃ Z, window.Rotation C R ρ completedSectors Z) ∧
      ∀ (Z Q : Unitary completedHilbert completedHilbert), window.Rotation C R ρ completedSectors Z →
      ∀ (F : FactorFamily (elementaryBoundary c)) {P : WeightedAxes} {m : ℕ → ℕ}
        (plan : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert),
        let X := QG.Scalar.Integration.finalCut F plan o
        let f := QG.Scalar.Integration.registeredFactors F plan o
        let w := Fields.field F.finalLaws plan o
        ∀ {q : Packets X} {A : CollisionData} {W : RadialDelay.Windows} {start : ℝ},
        Calibrated q A f W start → QG.Scalar.Integration.LowSectorIdentities F →
        (∀ v, finiteCount X 2 v → F.placement.map v = v) →
        F.regular.map = Z.trans Q → (∀ v, finiteCount X 1 v → Q v = v) →
        FieldCutEscape X (fieldPlacement f) →
        CellFrame.decaysOnFree X (unitaryOp (H := X.H) Q - 1) →
        ∀ ϑ : Cutoff, (∀ n ≥ 2, ∀ out d, FieldExcess X n d →
          FieldApproximation X (FieldOutput X ϑ) out (fun t => fieldOuter X f Q t (d t))) →
        PoleCorrelation w ∧ ∃ (z : Residues q f w) (M : Ends z) (T : Op X.H),
          z.D = markOperator w ∧
          z.vacuum = (fun j g => X.J (cutMark (lateShear c) completedSectors whiteBasis j g)) ∧
          OrderedVertex completedSectors (lateShear c) T ∧ OrderedColumns completedSectors T M ∧
          AnnularFieldLimits M ∧ FieldWaves M := by
  obtain ⟨d, hd, hz⟩ := splitting_ends C c R hρ hρ₀ hρ₁
  refine ⟨d, hd, fun window hw => ⟨(hz window hw).1, ?_⟩⟩
  intro Z Q hrot F P m plan o X f w q A W start h hLow hpl hV hQ he hfree ϑ houter
  obtain ⟨hcomplete, hpole, z, M, T, hD, hvac, hT, hm⟩ :=
    (hz window hw).2 Z Q hrot F plan o h hLow hpl hV hQ
  have ha : Assigned X f := (F.finalLaws.registeredAssignment plan o f rfl rfl).1.2.2
  have hact := SplittingWindows.Rotation.fieldGroupAction (x := X)
    completedSectors rfl C R hρ hρ₀ hρ₁ (hd.trans hw) hrot
  have hExp := hm.fieldExpansion hT whiteBasis rfl ha (QG.Scalar.Integration.registeredSupports F plan o hLow)
    hpl hvac h.generator h.ends hV hQ he (fun n _ => hact n) hfree houter
  exact ⟨hpole, z, M, T, hD, hvac, hT, hm, hExp.limits hm, hExp.waves hm h.generator hcomplete⟩

end QG.Scalar.Scattering.RadialRegistration
