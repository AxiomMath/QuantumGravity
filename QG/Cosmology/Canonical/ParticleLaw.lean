import QG.Cosmology.Model.Expanding
import QG.Canonical.BlackHoles.HighClock
import QG.Canonical.Scattering

/-! Volume VI and the maps in `sp:I:eq:maps`. The two flat products belong to the physical
solution before binding. Each factor acts on the full carrier, including its defect. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Canonical.DS
open ScalarModel ScalarModel.DS

variable {c : Constants} {H : Hilbert} {h : ℝ}

/-- Polynomial number and energy graphs, with one input order and
constant for both outputs. -/
def jointPowers (F : Fock H h) (U : Unitary H H) : Prop :=
  ∀ p : ℝ, 0 ≤ p → ∃ q C : ℝ, 0 ≤ q ∧ 0 < C ∧ ∀ v n e,
    Graph (F.number.power q) v n → Graph (F.energy.power q) v e →
    ∃ a b, Graph (F.number.power p) (U v) a ∧ Graph (F.energy.power p) (U v) b ∧
      ‖a‖ + ‖b‖ ≤ C * (‖n‖ + ‖e‖)

def principalMap {x : Realized c} (f : Factors x) :=
  (f.placement.trans f.regular).trans f.particle

structure ParticleLaw (c : Constants) where
  x : Realized c
  f : Factors x
  spectral : x.energyMap = f.particle.symm.trans f.radial
  field : x.J = principalMap f
  injections : IdentityInjections x
  fit : FullFit x.Q.cutoff x.C x.Q.embed
  before : ∀ U ∈ [f.binding, f.clockRotation, f.occupied, f.emission],
    ∀ v, U v = v
  J : ℝ
  clock : BH.HighClock x f J
  low : ∀ v, f.placement (x.F.number.P (Set.Iic 2) v) = x.F.number.P (Set.Iic 2) v
  graphs : ∀ U ∈ [f.particle, f.radial, f.regular, f.placement, x.energyMap, x.J,
      x.J.trans x.energyMap], GraphControl x.F.energy U ∧ GraphControl x.F.energy U.symm ∧
      jointPowers x.F U ∧ jointPowers x.F U.symm
  W : Field x
  A : CollisionData
  P : Packets x
  poleData : Residues P f W
  pole : PoleCorrelation W
  marks : Ends poleData
  lift : GeneratorLaw P A true
  ceilings : Ceilings P A
  angular : DeflectionLaw P A
  separate : QG.Canonical.WindowSeparation A c
  waves : CompleteWaves P f
  escape : ∀ n (j : Fin n → MarkKind) U, PacketCompact c U →
    ∀ out ε, 0 < ε → ∀ᶠ t in times out, ∀ u ∈ U,
      let v := x.J.symm (marks.C n j t u)
      ‖f.placement v - v‖ < ε ∧ ‖f.placement.symm v - v‖ < ε
  physical : FieldWaves marks
  hard : HardEstimates marks
  fast : QG.Canonical.FiveLegs marks
  five : FiveProbability marks

namespace ParticleLaw

def V (b : ParticleLaw c) (physical : Bool) : Unitary b.x.H b.x.H :=
  if physical then b.x.J.trans b.x.energyMap else b.x.energyMap

theorem factors (b : ParticleLaw c) :
    b.V false = b.f.particle.symm.trans b.f.radial ∧
      b.V true = (b.f.placement.trans b.f.regular).trans b.f.radial := by
  refine ⟨b.spectral, ?_⟩
  change b.x.J.trans b.x.energyMap = _
  rw [b.field,b.spectral]
  ext v
  simp only [principalMap, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]

theorem fixed {x : Realized c} {f g : Factors x} (hf : x.J = principalMap f)
    (hg : x.J = principalMap g) :
    (principalMap f).trans x.energyMap = (principalMap g).trans x.energyMap := by
  rw [← hf, ← hg]

theorem assigned (b : ParticleLaw c) : Assigned b.x b.f := by
  obtain ⟨g,g',_⟩ := b.graphs (b.x.J.trans b.x.energyMap) (by simp)
  refine ⟨b.spectral,?_,b.injections,g,g'⟩
  have hc : ∀ v, b.f.clockRotation.symm v = v :=
    fun v => b.f.clockRotation.symm_apply_eq.mpr (b.before _ (by simp) v).symm
  rw [b.field]
  ext v
  simp only [principalMap,Factors.finalMap,LinearIsometryEquiv.trans_apply,hc,
    b.before b.f.binding (by simp),b.before b.f.emission (by simp),
    b.before b.f.occupied (by simp)]

/-- Projection to the submitted flat law. The shear uses the identical cut. -/
def flat (b : ParticleLaw c) : ScalarModel.DS.Flat c where
  x := b.x
  f := b.f
  chosen := ⟨b.assigned,b.fit⟩
  tree := ⟨b.A,b.P,b.lift,b.waves,b.ceilings⟩

theorem same (b : ParticleLaw c) (j : Bool) : b.flat.V j = b.V j := by
  cases j
  · rfl
  · change (principalMap b.f).trans b.x.energyMap = b.x.J.trans b.x.energyMap
    rw [b.field]

theorem active (b : ParticleLaw c) (j : ℕ) (hj : b.clock.s.floor ≤ j) :
    let h := b.clock.data.windows
    let T := h.energy.window (h.activeEnergy j) j 1
    (∃ A, (h.fit j).operator = everywhere A ∧ ScalarModel.BH.bothSides T A) ∧
      ScalarModel.BH.bothSides T (h.correction j) :=
  BH.twoCompressions b.clock.data j hj

end ParticleLaw
end QG.Canonical.DS
