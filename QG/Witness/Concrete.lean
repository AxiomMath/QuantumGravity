import QG.Boson.Supply
import QG.Witness.FirstGraph

/-! The installed cut, displacements, Fock Hamiltonian and all stage
targets are fixed at each positive pair before any fit. A calibration
of just the single waits also pins every one of these targets. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Witness
open ScalarModel Construction Boson

def cutVector (c : Constants) (z : Label) : completedHilbert.E :=
  (cut c).W z (fock c.hbar).o

theorem cutTotal (c : Constants) : Recognition.Total (cutVector c) :=
  (Recognition.totalSpan _).mpr ((completedSectors.annular_dense c.quantum).mono
    ((lateShear c).cut_span completedSectors whiteBasis))

/-- Calibration of the finite tests at a specified cut energy map. The elementary fit uses
the identity here. -/
structure CutStages (c : Constants) (B : Unitary completedHilbert completedHilbert) where
  columns : StageColumns c completedHilbert
  wait : ∀ z t, B (columns.values 1 [.heat 0,.disp 0] (Cutoffs.waitSample z t)) =
    (fock c.hbar).free t (B (cutVector c z))

abbrev FreeStages (c : Constants) :=
  CutStages c (LinearIsometryEquiv.refl ℂ completedHilbert.E)

theorem runsUnique {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {X Y : Cutoffs.Values H}
    (hx : Cutoffs.Runs D X) (hy : Cutoffs.Runs D Y) : X = Y := by
  funext n w z
  induction w with
  | nil => rw [hx.start,hy.start]
  | cons m w ih =>
    have h := hx.step n m w z
    rw [ih] at h
    exact Spectral.graphUnique h (hy.step n m w z)

variable {c : Constants} {p : Plan c} {C : Continuum c.hbar}

def columnsOfTests (D : Cutoffs.FiniteData p) (U : Placement D.regulator C)
    {Z : Cutoffs.Values C.H} (T : Cutoffs.StageTests D.regulator C U D.visits.values Z) :
    StageColumns c C.H :=
  ⟨p,D,U,Z,T.stage,T.cofinal,T.test⟩

namespace FreeStages

def ofTests (D : Cutoffs.FiniteData p) (U : Placement D.regulator (Boson.continuum c))
    (T : Cutoffs.StageTests D.regulator (Boson.continuum c) U D.visits.values (Boson.values c)) :
    FreeStages c :=
  ⟨columnsOfTests D U T, (elementaryCalibration (b := elementaryBoundary c) _).mp
    (Boson.runs c).calibrated⟩

variable (I : FreeStages c)

theorem energy (z : Label) :
    Graph (fock c.hbar).energy.operator (cutVector c z)
      (I.columns.values 1 [.energy,.disp 0] (Cutoffs.waitSample z 0)) :=
  I.columns.firstEnergy (orbit c) (cutTotal c) I.wait z

def stages : StageFit c (elementaryBoundary c).continuum :=
  StageColumns.attach _ I.columns ((elementaryCalibration (b := elementaryBoundary c) _).mpr I.wait)

theorem values : I.columns.values = Boson.values c := runsUnique I.stages.runs (Boson.runs c)

def inputs := (elementaryBoundary c).withFit I.stages.approximation

theorem result :
    let x := I.inputs.witness
    ElementaryPoint x ∧ FullFit x.Q.cutoff x.C x.Q.embed ∧ BothTests x ∧ MixedCounts x ∧
    (∀ a, SiteLimits x.Q.cutoff a) ∧ (∀ a v, x.Q.embed a v = I.columns.place a v) ∧
    (∀ out v, Tendsto (fun t => x.wait (-t) (x.F.free t v)) (times out) (𝓝 (waveMap x out v)) ∧
      Tendsto (fun t => x.F.free (-t) ((x.θ.comparison.phaseShift out t).symm
        ((x.Q.comparison out).toContinuousLinearMap.adjoint (x.wait t v))))
        (times out) (𝓝 ((freeWave I.inputs out).symm v))) ∧
    ∀ v, (freeWave I.inputs true).symm (freeWave I.inputs false v) = collision x 1 v ∧
      collision x 1 v = v :=
  ⟨I.inputs.realizes.1,I.inputs.realizes.2,testsOfFit I.inputs.realizes.2,elementaryMixed I.stages,
    I.stages.siteLimits,fun _ _ => rfl,
    fun out v => ⟨freeWaveLimit I.inputs out v,freeInverseLimit I.inputs out v⟩,
    freeScattering I.inputs⟩

end FreeStages

theorem suppliersOfColumns (h : ∀ c, Nonempty (FreeStages c)) :
    ∀ c, Nonempty (ElementaryInputs c) := fun c => (h c).map FreeStages.inputs

theorem elementaryOfColumns (h : ∀ c, Nonempty (FreeStages c)) : Elementary :=
  elementaryOfSuppliers (suppliersOfColumns h)

/-- The residual supply at the prescribed boundary. Every comparison here is on the finite
values, before any entire-operator limit. -/
def FiniteSupply : Prop :=
  ∀ c : Constants, ∃ (p : Plan c) (D : Cutoffs.FiniteData p)
    (U : Placement D.regulator (Boson.continuum c)),
    Nonempty (Cutoffs.StageTests D.regulator (Boson.continuum c) U D.visits.values (Boson.values c))

theorem finiteSupplyIff : FiniteSupply ↔ ∀ c, Nonempty (FreeStages c) := by
  constructor
  · intro h c
    obtain ⟨p,D,U,⟨T⟩⟩ := h c
    exact ⟨FreeStages.ofTests D U T⟩
  intro h c
  obtain ⟨I⟩ := h c
  refine ⟨I.columns.plan,I.columns.data,I.columns.place,?_⟩
  rw [← I.values]
  exact ⟨I.stages.stages⟩

theorem suppliers (h : FiniteSupply) : ∀ c, Nonempty (ElementaryInputs c) :=
  suppliersOfColumns (finiteSupplyIff.mp h)

theorem theoremTwo (h : FiniteSupply) : Elementary := elementaryOfSuppliers (suppliers h)

end QG.Witness
