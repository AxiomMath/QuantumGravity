import QG.Scalar.Scattering.PairComparison.PairSelection
import QG.Scalar.Scattering.PairMarkedLimits
import QG.Scalar.Scattering.FieldRegisteredFit

/-! Transport the original pair prescription to its own registration.
All six radial maps and the Einstein particle calibration precede the
choice of the two plans. -/

noncomputable section
open scoped ContDiff
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Witness Boson Canonical QG.Approximation Fields
open private atCutOutput from QG.Scalar.Scattering.FieldRegisteredFit

variable {c : Constants} {A : CollisionData}
    {σ : Comparison completedHilbert} {q : Packets (before c σ)}

def PairSelection.factor (S : PairSelection q A) (U : S.upper) (he : U.fit = S.fit) :
    FactorMap (elementaryBoundary c) where
  map := S.radial U
  symmetry := S.equivariant U
  forward := (S.graphs U he).1
  backward := (S.graphs U he).2.1

variable {P : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (plan : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert)

local notation "X" => QG.Scalar.Integration.finalCut F plan o
local notation "f" => QG.Scalar.Integration.registeredFactors F plan o
local notation "w" => Fields.field F.finalLaws plan o

namespace PairSelection
variable {p : Packets (before c o.comparison)} (S : PairSelection p A)
local notation "p₁" => atCut F plan o p

set_option maxHeartbeats 1000000 in
theorem registeredRadial (U : S.upper) (he : U.fit = S.fit) (hf : F.radial = S.factor U he) :
    GeneratorLaw p₁ A false ∧ RadialGroup.RadialEnds f ∧ DS.jointPowers (X).F (f).radial ∧
      DS.jointPowers (X).F (f).radial.symm := by
  have hr : (factors F o).radial = S.radial U := congrArg FactorMap.map hf
  have hg := S.graphs U he
  rw [← hr] at hg
  have hends : RadialGroup.RadialEnds (factors F o) := S.ends U hr
  exact ⟨S.generator, hends, hg.2.2.1, hg.2.2.2⟩

set_option maxHeartbeats 1400000 in
theorem registeredOuter (U : S.upper) (he : U.fit = S.fit) (hf : F.radial = S.factor U he)
    (Q : Unitary completedHilbert completedHilbert)
    (hQ : ∀ out, FieldAction out (fieldFamilies X) (fieldFamilies X) (unitaryOp Q)) :
    ∀ n ≥ 2, ∀ out u, FieldExcess X n u →
      FieldApproximation X (FieldOutput X (trialPhysicalLogCutoff c)) out
        (fun t => fieldOuter X f Q t (u t)) := by
  intro n hn out u hu
  have hr : (factors F o).radial = S.radial U := congrArg FactorMap.map hf
  have hfit : FittedFieldAction U.fit := by rw [he]; exact S.field
  have h := S.low.fieldOuter S.generator S.ratio_eq U hr Q hQ hfit n hn out u hu
  intro ε hε
  obtain ⟨z,hz,ht⟩ := h ε hε
  exact ⟨z, atCutOutput F plan o o.comparison hz, ht⟩

set_option maxHeartbeats 1600000 in
/-- Both marked limits at the same fit that gives the collision phases. -/
theorem registeredWaves (U : S.upper) (he : U.fit = S.fit) (hf : F.radial = S.factor U he)
    {a : ℝ} {T : ParticleCalibration.Table c}
    (K : ParticleCalibration.Calibration c S.design.windows S.fit.region.carrierStart a
      S.blocks.trialPower T) (hk : F.particle = K.particle)
    {N : ℕ} (C : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {window : SplittingWindows N c} (hd : 25 ≤ window.d)
    {Z Q : Unitary completedHilbert completedHilbert}
    (hrot : window.Rotation C R ρ completedSectors Z) (hZ : SingleTransport p₁ Z)
    (hLow : QG.Scalar.Integration.LowSectorIdentities F)
    (hpl : ∀ v, finiteCount X 2 v → F.placement.map v = v)
    (hV : F.regular.map = Z.trans Q) (hQ : ∀ v, finiteCount X 1 v → Q v = v)
    (hesc : FieldCutEscape X (fieldPlacement f))
    (hfree : CellFrame.decaysOnFree X (unitaryOp (H := (X).H) Q - 1))
    (hreg : ∀ out, FieldAction out (fieldFamilies X) (fieldFamilies X) (unitaryOp Q)) :
    CompleteWaves p₁ f ∧ PoleCorrelation w ∧
      ∃ (z : Residues p₁ f w) (M : Ends z) (T : Op (X).H),
        z.D = markOperator w ∧
        z.vacuum = (fun j k => (X).J (cutMark (lateShear c) completedSectors whiteBasis j k)) ∧
        OrderedVertex completedSectors (lateShear c) T ∧ OrderedColumns completedSectors T M ∧
        AnnularFieldLimits M ∧ FieldWaves M := by
  obtain ⟨g,hr,_⟩ := S.registeredRadial F plan o U he hf
  have hp := K.defect
  rw [← show F.particle.map = K.particle.map from congrArg FactorMap.map hk] at hp
  exact pairMarkedLimits F plan o C R hρ hρ₀ hρ₁ hd hrot hZ g S.ratio_eq hr hp hLow hpl hV
    hQ hesc hfree (trialPhysicalLogCutoff c) (S.registeredOuter F plan o U he hf Q hreg)

end PairSelection

end QG.Scalar.Scattering.RadialRegistration
