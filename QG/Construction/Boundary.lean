import QG.ScalarModel.Realization
import QG.Recognition.Charges
import QG.Recognition.Stone

/-! Volume I, shear and label-graphs. Keep the joint Fock PVM and the cut
field on their original carrier, including the signs of all four translations. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Construction
open ScalarModel

variable {c : Constants} {H : Hilbert} {hbar : ℝ}

/-- Orbit and spectral laws on the diagonal sector representation. -/
structure FreeOrbit (F : Fock H hbar) where
  V : Four → Unitary H H
  spectral : ∀ a v, V a v = F.charge.bounded (character hbar a) v
  strong : ∀ v, Continuous fun a => V a v
  future : F.charge.P coneᶜ = 0
  normalized : ⟪F.o, F.o⟫_ℂ = 1
  stationary : ∀ t, V (-t, 0) F.o = F.o
  unique : ∀ v, Graph F.energy.operator v 0 → ∃ s : ℂ, v = s • F.o

/-- The characteristic identity for the Wick limit suffices for the maximal Stone graph. -/
structure CutLaws (B : BoundaryData c H) where
  field : Label → Spectrum H
  spectral : ∀ z t v, B.cut.W (t • z) v = (field z).bounded (Recognition.wave t) v
  vacuum : ∀ z, B.fock.o ∈ (field z).operator.domain
  zero : ∀ v, B.cut.W 0 v = v
  inverse : ∀ z v, B.cut.W z (B.cut.W (-z) v) = v
  weyl : ∀ z w v, B.cut.W z (B.cut.W w v) =
    phase c.hbar (sigma z w) • B.cut.W (z + w) v
  strong : ∀ v, Continuous fun z => B.cut.W z v
  commutant : ∀ T : Op H, (∀ z v, T (B.cut.W z v) = B.cut.W z (T v)) →
    ∃ s : ℂ, ∀ v, T v = s • v
  displaced : ∀ z, B.cut.W z B.fock.o ∈ B.fock.energy.root.domain
  dense : ∀ v : B.fock.energy.root.domain, ∀ ε : ℝ, 0 < ε →
    ∃ w : B.fock.energy.root.domain,
      (w : H.E) ∈ Submodule.span ℂ (Set.range (fun z => B.cut.W z B.fock.o)) ∧
      ‖(v : H.E) - w‖ ^ 2 + ‖B.fock.energy.root v - B.fock.energy.root w‖ ^ 2 < ε ^ 2

namespace FreeOrbit
open Recognition
variable {F : Fock H hbar} (T : FreeOrbit F)

theorem groupLaw (a b : Four) (v : H.E) : T.V a (T.V b v) = T.V (a + b) v := by
  rw [T.spectral, T.spectral, T.spectral, boundedMul _ (charBB _ _) (charBB _ _), charAdd]

theorem identity (v : H.E) : T.V 0 v = v := by
  rw [T.spectral, charZero, boundedOne]

theorem time (t : ℝ) (v : H.E) : T.V (-t, 0) v = F.free t v := by
  let E := (marginal F.charge measurable_fst).spectral
  have law (u : H.E) : E.law u = F.energy.law u := by
    let := E.finite u
    let := F.energy.finite u
    refine finiteMeasureExt fun s hs => ?_
    rw [E.mass _ _ hs, F.energy.mass _ _ hs, F.totalEnergy _ hs]
    rfl
  have eq : E.bounded (forward hbar t) = F.free t := by
    apply operatorDiag
    intro u
    rw [Fock.free, boundedDiag E (forwardBB _ _), boundedDiag F.energy (forwardBB _ _), law]
  have sign : character hbar (-t, 0) = forward hbar t ∘ Prod.fst := by
    ext p
    simp [character, forward, neg_div]
  rw [T.spectral, sign, ← marginalBounded _ measurable_fst (forwardBB _ _)]
  exact congrArg (fun A : Op H => A v) eq

include T in
theorem positive : F.energy.nonnegative := by
  rw [Spectrum.nonnegative, F.totalEnergy _ measurableSet_Iio]
  exact positiveMarginal F.charge T.future

end FreeOrbit

variable {B : BoundaryData c H} (T : FreeOrbit B.fock) (L : CutLaws B)

def cutSystem : System Label H.E c.hbar where
  hbar_pos := c.quantum
  vacuum := B.fock.o
  normalized := T.normalized
  act
    | .disp z => B.cut.W z
    | .wait t => T.V (-t, 0)
  cancel l v := by
    cases l with
    | disp z => exact L.inverse z v
    | wait t =>
      change T.V (-t, 0) (T.V (- -t, 0) v) = v
      rw [T.groupLaw, show ((-t, 0) : Four) + (- -t, 0) = 0 by ext <;> simp, T.identity]
  stationary := T.stationary
  wait_add s t v := by
    change T.V (-s, 0) (T.V (-t, 0) v) = T.V (-(s + t), 0) v
    rw [T.groupLaw, neg_add]
    simp
  sigma := sigma
  weyl := L.weyl

def cutDynamics : Dynamics H c.hbar where
  S := cutSystem T L
  energy := B.fock.energy
  positive := T.positive
  zero := Recognition.stationaryZero (cutSystem T L) _ T.time
  wait := T.time
  field := L.field
  stone z := Recognition.stoneOfGroup _ (L.spectral z)

def elementaryContinuum : Continuum c.hbar where
  H := H
  D := cutDynamics T L
  skew := rfl
  zeroLabel := L.zero
  strong := L.strong
  irreducible := L.commutant
  generators := L.vacuum
  simple := T.unique
  core := ⟨L.displaced, L.dense⟩
  charge := B.fock.charge
  future := T.future
  energy := B.fock.totalEnergy
  V := T.V
  translates := T.spectral
  groupLaw := T.groupLaw
  stronglyContinuous := T.strong
  time _ := rfl
  normal := globalConsistency H

end QG.Construction
