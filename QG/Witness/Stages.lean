import QG.Cutoffs.Main
import QG.Witness.PowerSupply
import QG.Witness.Supplies

/-! Fixed-site convergence at the two chosen placements. A stage input comprises finite
tests, the common placement, and the bounded wait calibration for the specified continuum.
The infinite law and the orientations on all sites come from the same series. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Witness
open ScalarModel Construction

variable {c : Constants} {C : Continuum c.hbar}

/-- The continuum, including its energy and cut displacements, is an
input. The stage targets need to be identified only on single waits. -/
structure StageFit (c : Constants) (C : Continuum c.hbar) where
  plan : Plan c
  data : Cutoffs.FiniteData plan
  place : Placement data.regulator C
  values : Cutoffs.Values C.H
  stages : Cutoffs.StageTests data.regulator C place data.visits.values values
  calibration : Cutoffs.Calibrated C.D values

/-- The original fixed-site comparison, together with the stronger
operator norm conclusions available on the chosen construction. -/
def SiteLimits (r : Regulator c) (a : Site) : Prop :=
  let A := r.law a
  FixedDegreeLimit r a ∧ GroundAt r a ∧ (A none).dyn.simple ∧
    Tendsto (fun m => resolvent (A (some m))) (degreeTail a r.series) (𝓝 (resolvent (A none))) ∧
    Tendsto (fun m => Cutoffs.groundProjection (A (some m)).dyn) (degreeTail a r.series)
      (𝓝 (Cutoffs.groundProjection (A none).dyn))

def Eligible {bg bs : ℕ} {J : ℕ → ℕ → ℕ} (L : Setting bg bs J → Level) : Prop :=
  ∀ i, L i = none ∨ ∃ d w, Even d ∧ J i.g i.s ≤ d ∧ L i = some (d,w)

/-- A setting may change both its degree and its wall or use the
entire oscillator. Both original kernels are tested after this choice. -/
def MixedCounts (x : Realized c) : Prop :=
  ∀ bg bs (L : Setting bg bs x.Q.cutoff.series.threshold → Level), Eligible L →
    CountLimits x.Q.cutoff x.C x.Q.embed bg bs L ∧
    Tests (x.Q.cutoff.array bg bs L) x.C.kernel x.C.extended

namespace StageFit
variable (I : StageFit c C)

def approximation : Approximation c C :=
  I.data.fromStages I.stages I.calibration

theorem runs : Cutoffs.Runs C.D I.values :=
  I.stages.runs I.data.fixed.runs I.calibration

theorem siteLimits (a : Site) : SiteLimits I.data.regulator a :=
  let h := I.data.site a
  ⟨h.2.1, fixedGround a h.2.1, h.1, I.data.normResolvent a, I.data.normProjection a⟩

theorem selected (bg bs : ℕ) (L : Setting bg bs I.plan.series.threshold → Level)
    (hl : Eligible L) : Rectangle I.data.regulator C I.place bg bs L :=
  Cutoffs.Estimates.selected (r := I.data.regulator) bg bs L hl
    (I.data.estimates I.runs I.stages) I.data.law

end StageFit

open Boson in
/-- Boundary inputs on the completed carrier. -/
def CompletedStages : Prop :=
  ∀ c : Constants, ∃ (W : CutField c completedHilbert (fock c.hbar))
    (L : CutLaws (completedBoundary W)) (hne : Inequivalent W),
    Nonempty (StageFit c (fromBoundary (completedBoundary W) L hne).continuum)

theorem suppliersOfStages (supply : CompletedStages) :
    ∀ c, Nonempty (ElementaryInputs c) := by
  intro c
  obtain ⟨W,L,hne,⟨I⟩⟩ := supply c
  exact ⟨(fromBoundary (completedBoundary W) L hne).withFit I.approximation⟩

theorem elementaryOfStages (supply : CompletedStages) : Elementary :=
  elementaryOfSuppliers (suppliersOfStages supply)

variable {b : ElementaryBoundary c} {m : Identification b.H}

theorem elementaryCalibration (Z : Cutoffs.Values b.H) :
    Cutoffs.Calibrated b.continuum.D Z ↔
      ∀ z t, Z 1 [.heat 0,.disp 0] (Cutoffs.waitSample z t) =
        b.boundary.fock.free t (b.boundary.cut.W z b.boundary.fock.o) := by
  unfold Cutoffs.Calibrated
  refine forall_congr' fun z => forall_congr' fun t => ?_
  change _ = b.free.V (-t,0) (b.boundary.cut.W z b.boundary.fock.o) ↔ _ = _
  rw [b.free.time]

theorem MapLaws.cutCalibration (h : MapLaws b m) (hc : CutPowerCore b) (Z : Cutoffs.Values b.H) :
    Cutoffs.Calibrated (h.onCut.continuum hc).D Z ↔
      ∀ z t, m.spectral (m.field (Z 1 [.heat 0,.disp 0] (Cutoffs.waitSample z t))) =
        b.boundary.fock.free t (m.spectral (m.field (b.boundary.cut.W z b.boundary.fock.o))) := by
  let B := m.field.trans m.spectral
  unfold Cutoffs.Calibrated
  refine forall_congr' fun z => forall_congr' fun t => ?_
  change _ = B.symm (b.free.V (-t,0) (B (b.boundary.cut.W z b.boundary.fock.o))) ↔
    B _ = b.boundary.fock.free t _
  rw [B.eq_symm_apply, b.free.time]
  rfl

variable (I₀ : StageFit c b.continuum)

theorem elementaryMixed : MixedCounts (b.withFit I₀.approximation).witness := by
  intro bg bs L hl
  have h := (I₀.selected bg bs L hl).limits
  exact ⟨h, Recognition.necessity _ b.continuum _ h.2.1⟩

include I₀ in
theorem StageFit.cutCore : CutPowerCore b := cutPowerCore I₀.runs

variable (h : MapLaws b m) (hc : CutPowerCore b)
    (I : StageFit c (h.onCut.continuum hc)) (o : OperatingData b.H)

theorem MapLaws.prescribedMixed : MixedCounts (h.realized hc I.approximation o) := by
  intro bg bs L hl
  have p := (moveRectangle (h.cutIntertwines hc) (I.selected bg bs L hl)).limits
  exact ⟨p, Recognition.necessity _ (h.continuum hc) _ p.2.1⟩

/-- The all-site comparison on the elementary regulator supplies a
fact about the cut domain. Both the estimates and the plan for the
relative Hamiltonian are supplied separately, before the final map. -/
theorem twoAssignments (I₁ : StageFit c (h.onCut.continuum I₀.cutCore))
    (f : Factors (h.realized I₀.cutCore I₁.approximation o))
    (he : m.spectral = f.particle.symm.trans f.radial) (hj : m.field = f.finalMap) :
    let i := b.withFit I₀.approximation
    let x₀ := i.witness
    let x := h.realized I₀.cutCore I₁.approximation o
    (ElementaryPoint x₀ ∧ FullFit x₀.Q.cutoff x₀.C x₀.Q.embed ∧ BothTests x₀ ∧ MixedCounts x₀) ∧
    ((ScalarContinuum x ∧ installedArrays x ∧ Assigned x f) ∧ BothTests x ∧ MixedCounts x) ∧
    (∀ a, SiteLimits x₀.Q.cutoff a ∧ SiteLimits x.Q.cutoff a) ∧
    (∀ a v, x₀.Q.embed a v = I₀.place a v) ∧
    (∀ a v, x.Q.embed a v = m.field (I₁.place a v)) ∧
    (∀ out v, Tendsto (fun t => x₀.wait (-t) (x₀.F.free t v)) (times out) (𝓝 (waveMap x₀ out v))) ∧
    ∀ v, (freeWave i true).symm (freeWave i false v) = collision x₀ 1 v ∧ collision x₀ 1 v = v := by
  let i := b.withFit I₀.approximation
  let x := h.realized I₀.cutCore I₁.approximation o
  have fit := h.fitted I₀.cutCore I₁.approximation o
  have a : Assigned x f := h.assigned I₀.cutCore I₁.approximation o f he hj
  exact ⟨⟨i.realizes.1, i.realizes.2, testsOfFit i.realizes.2, elementaryMixed I₀⟩,
    ⟨(fixedFactors x f).mpr ⟨fit,a⟩, testsOfFit fit,
      h.prescribedMixed I₀.cutCore I₁ o⟩,
    fun s => ⟨I₀.siteLimits s,I₁.siteLimits s⟩,fun _ _ => rfl,fun _ _ => rfl,
    freeWaveLimit i,freeScattering i⟩

end QG.Witness
