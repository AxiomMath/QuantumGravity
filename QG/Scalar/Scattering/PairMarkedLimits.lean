import QG.Scalar.Scattering.FieldRegistered
import QG.Scalar.Scattering.Radial.RadialSingleWaves

/-! Marked limits on the registered cut for the pair prescription. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Boson Witness Canonical LogMass RadialGroup QG.Approximation Fields

variable {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X" => QG.Scalar.Integration.finalCut F plan o
local notation "f" => QG.Scalar.Integration.registeredFactors F plan o
local notation "w" => Fields.field F.finalLaws plan o

/-- The pair generator supplies the wave and single-particle identities used
by the ordered columns of the registered field. -/
theorem pairMarkedLimits {N : ℕ} (C : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {window : SplittingWindows N c} (hd : 25 ≤ window.d)
    {Z Q : Unitary completedHilbert completedHilbert}
    (hrot : window.Rotation C R ρ completedSectors Z)
    {q : Packets X} {A : CollisionData} (hZ : SingleTransport q Z)
    (g : GeneratorLaw q A false) (hA : A.ratio = ratio)
    (hR : RadialEnds f) (hParticle : CellFrame.decaysOnFree X (unitaryOp (f).particle - 1))
    (hLow : QG.Scalar.Integration.LowSectorIdentities F)
    (hpl : ∀ v, finiteCount X 2 v → F.placement.map v = v)
    (hV : F.regular.map = Z.trans Q) (hQ : ∀ v, finiteCount X 1 v → Q v = v)
    (hesc : FieldCutEscape X (fieldPlacement f))
    (hfree : CellFrame.decaysOnFree X (unitaryOp (H := (X).H) Q - 1))
    (ϑ : Cutoff) (houter : ∀ n ≥ 2, ∀ out d, FieldExcess X n d →
      FieldApproximation X (FieldOutput X ϑ) out (fun t => fieldOuter X f Q t (d t))) :
    CompleteWaves q f ∧ PoleCorrelation w ∧
      ∃ (z : Residues q f w) (M : Ends z) (T : Op (X).H),
        z.D = markOperator w ∧
        z.vacuum = (fun j k => (X).J (cutMark (lateShear c) completedSectors whiteBasis j k)) ∧
        OrderedVertex completedSectors (lateShear c) T ∧ OrderedColumns completedSectors T M ∧
        AnnularFieldLimits M ∧ FieldWaves M := by
  have ha : Assigned X f := (F.finalLaws.registeredAssignment plan o f rfl rfl).1.2.2
  have hs := QG.Scalar.Integration.registeredSupports F plan o hLow
  have hsingle := radial_single_spectral g rfl hR
  have hcomplete : CompleteWaves q f :=
    completeWaves_of_radial g rfl hR hParticle hsingle (pairGenerator_boost hA g)
  have htransport := hZ.installed ha hs hpl g hR hV hQ
  obtain ⟨hpole, z, hD, hvac⟩ :=
    physical_residues q completedSectors whiteBasis rfl ha w hsingle htransport
  obtain ⟨M, T, hT, hm⟩ := physical_ends completedSectors whiteBasis rfl ha z
  have hact := SplittingWindows.Rotation.fieldGroupAction (x := X)
    completedSectors rfl C R hρ hρ₀ hρ₁ hd hrot
  have hExp := hm.fieldExpansion hT whiteBasis rfl ha hs
    hpl hvac g hR hV hQ hesc (fun n _ => hact n) hfree houter
  exact ⟨hcomplete, hpole, z, M, T, hD, hvac, hT, hm, hExp.limits hm, hExp.waves hm g hcomplete⟩

end QG.Scalar.Scattering.RadialRegistration
