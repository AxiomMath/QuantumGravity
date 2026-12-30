import QG.Scalar.Integration.Splitting.RegisteredSplittingInvariance
import QG.Scalar.Integration.Splitting.RegisteredSplittingFactor
import QG.Scalar.Integration.Splitting.RegisteredSplittingApplied
import QG.Scalar.Scattering.Products.OrderedInstalled

/-! Install one literal splitting factor, with the pole floor and the
finite order price fixed jointly before the two stage selections.
The same input works at any compatible cut of the completed space. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace ContDiff

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering Witness Canonical.RadialDelay
open QG.Approximation
open Scattering.RadialRegistration (Calibrated)

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Windows} {C : WickVertexCubeFamily N}

/-- All shell indices and both signs are read from the chosen physical
factor. Its residues, normalized marks and cubic columns apply on any
compatible final registration. -/
structure Choice (c : Constants) {N : ℕ} (C : WickVertexCubeFamily N)
    (q : ℕ) (ε : ℝ) (j₀ : ℕ) (W : Windows) where
  window : SplittingWindows N c
  start : 25 ≤ window.d
  scheduled : Scheduled W j₀ window
  inner : FactorMap (elementaryBoundary c)
  rotation : window.Rotation C (ramp c) (profile c) completedSectors inner.map
  forward : Accurate completedSectors c q ε inner.map
  inverse : Accurate completedSectors c q ε inner.map.symm
  ends : ∀ (Q : Unitary completedHilbert completedHilbert)
    (F : FactorFamily (elementaryBoundary c)) {P : WeightedAxes} {m : ℕ → ℕ}
    (plan : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert),
      let X := finalCut F plan o
      let f := registeredFactors F plan o
      let w := Fields.field F.finalLaws plan o
      ∀ {p : Packets X} {A : CollisionData} {a : ℝ},
        Calibrated p A f W a → LowSectorIdentities F →
        (∀ v, finiteCount X 2 v → F.placement.map v = v) →
        F.regular.map = inner.map.trans Q → (∀ v, finiteCount X 1 v → Q v = v) →
        CompleteWaves p f ∧ PoleCorrelation w ∧
        ∃ (z : Residues p f w) (M : Ends z) (T : Op X.H),
          z.D = markOperator w ∧
          z.vacuum = (fun j g => X.J (cutMark (lateShear c) completedSectors whiteBasis j g)) ∧
          OrderedVertex completedSectors (lateShear c) T ∧ OrderedColumns completedSectors T M

/-- One kernel and one stage floor suffice for every continuation
having the pre-trial logarithmic stage bound. -/
theorem exists_choice (c : Constants) (q : ℕ) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ C : WickVertexCubeFamily N, ∃ first : ℕ, 3 < first ∧
      ∀ j₀ ≥ first, ∀ W : Windows, StageBound c W j₀ →
        Nonempty (Choice c C q ε j₀ W) := by
  obtain ⟨N, ⟨C⟩⟩ := wickVertexShellFamily_exists
  obtain ⟨d₀, hd₀, hEnds⟩ := RadialRegistration.splitting_ends C c (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2
  obtain ⟨i, hi, hw⟩ := exists_minimum (c := c) d₀
  obtain ⟨j, _, hLate⟩ := late C c q hε
  refine ⟨N, C, max i j, hi.trans_le (le_max_left _ _), ?_⟩
  intro j₀ hj₀ W hW
  have hi' := (le_max_left _ _).trans hj₀
  obtain ⟨d, hd, h⟩ := hw j₀ hi' W hW
  obtain ⟨w, he, ht⟩ := windows C (hi.trans_le hi') hW h
  have hstart : d₀ ≤ w.d := hd.trans_eq he.symm
  have h25 := hd₀.trans hstart
  obtain ⟨Z, hZ, hF, hB⟩ := hLate j₀ ((le_max_right _ _).trans hj₀) ht h25 completedSectors
  let P := factor ht h25 C hZ (equivariant hZ)
  refine ⟨⟨w, h25, ht, P, hZ, hF, hB, ?_⟩⟩
  intro Q F axes m plan o X f field p A a
  exact (hEnds w hstart).2 Z Q hZ F plan o (q := p) (A := A) (W := W) (start := a)

variable (D : Choice c C q ε j₀ W) (Q : FactorMap (elementaryBoundary c))

def Choice.regular : FactorMap (elementaryBoundary c) := D.inner.trans Q

theorem Choice.orders {p : ℝ} (hp : 0 ≤ p) :
    let E := (completedSectors.fock c.hbar).energy
    PowerOrderOn E D.inner.map univ p p ∧ PowerOrderOn E D.inner.map.symm univ p p :=
  energy D.scheduled D.start C completedSectors D.rotation hp

theorem Choice.numberGraphs
    (hq : Canonical.DS.jointPowers (completedSectors.fock c.hbar) Q.map ∧
      Canonical.DS.jointPowers (completedSectors.fock c.hbar) Q.map.symm) :
    Canonical.DS.jointPowers (completedSectors.fock c.hbar) (D.regular Q).map ∧
      Canonical.DS.jointPowers (completedSectors.fock c.hbar) (D.regular Q).map.symm :=
  regularJoint D.scheduled D.start C D.rotation Q hq

theorem Choice.reverse {p : ℝ} (hp : 0 ≤ p)
    (hq : PowerOrderOn (completedSectors.fock c.hbar).energy Q.map.symm univ p p) :
    PowerOrderOn (completedSectors.fock c.hbar).energy (D.regular Q).map.symm univ p p :=
  regularEnergy D.scheduled D.start C D.rotation Q hp hq

end QG.Scalar.Integration.RegisteredSplitting
