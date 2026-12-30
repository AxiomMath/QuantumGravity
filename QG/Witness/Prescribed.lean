import QG.Witness.Continuum
import QG.Construction.Assignment
import QG.ScalarModel.Scattering

/-! Volumes I and V · Fix both maps before the fit and retain the actual comparison,
calibration choices and access rule in the realization. -/

noncomputable section
namespace QG.Witness
open ScalarModel Construction

variable {c : Constants} {H : Hilbert}

/-- Slots outside the geometric fit. The comparison generator, injection
data and availability are supplied for the particular experiment. -/
structure OperatingData (H : Hilbert) where
  transitions : Set SectionChange
  comparison : Comparison H
  inject : ∀ s v, comparison.inject s v = v
  phase : ∀ s t v, comparison.phaseShift s t v = v
  calibrate : List (CalibrationRow H)
  readings : List ℝ
  selected : Fits calibrate [] readings
  available : Request H → Bool

variable {b : ElementaryBoundary c} {m : Identification b.H}

namespace MapLaws

variable (h : MapLaws b m) (hc : CutPowerCore b)
  (a : Approximation c (h.onCut.continuum hc)) (o : OperatingData b.H)

def prescription : Prescription c b.H where
  classical := ⟨a.plan.chart, o.transitions⟩
  tests := ⟨a.plan.original, a.plan.flow⟩
  finiteLaw := a.plan.series
  identify := m
  boundary := b.boundary
  comparison := o.comparison
  calibrate := o.calibrate
  available := o.available

def solution : Solution (h.continuum hc) (h.prescription hc a o) where
  cutoff := a.operators.regulator
  reductions := rfl
  lists := rfl
  changes := rfl
  coefficients := rfl
  embed := fun s => (a.place s).trans m.field
  vacuum := rfl
  fields _ _ := rfl
  charges := chargeTransport m
  boosts g := Recognition.conjugate m.spectral.symm (b.boundary.fock.boost g)
  action _ _ := rfl
  comparison := o.comparison.inject
  injections := rfl
  readings := o.readings
  selected := o.selected
  operation req := if o.available req then some req.proposed else none
  implements _ := rfl

def realized : Realized c := ⟨h.continuum hc, h.prescription hc a o, h.solution hc a o⟩

theorem fitted :
    let x := h.realized hc a o
    FullFit x.Q.cutoff x.C x.Q.embed :=
  (moveApproximation (h.cutIntertwines hc) a).fit

theorem injections : IdentityInjections (h.realized hc a o) :=
  ⟨o.inject, o.phase⟩

theorem identification (s : Site) (v : (a.plan.H s).E) :
    (h.realized hc a o).Q.embed s v = m.field (a.place s v) :=
  rfl

/-- The time, charge and multiplication graph laws hold independently of
the oscillator estimates. All graph statements use both directions. -/
theorem physicalLaw :
    let x := h.realized hc a o
    (∀ t v, x.energyMap (x.wait t v) = x.F.free t (x.energyMap v)) ∧
    (∀ (f : Four → ℂ), Measurable f → ∀ v w, Graph (x.C.charge.mult f) v w ↔
      Graph (x.F.charge.mult f) (x.energyMap v) (x.energyMap w)) ∧
    (∀ (f : ℝ → ℂ), Measurable f → ∀ v w, Graph (x.D.energy.mult f) (x.J v) (x.J w) ↔
      Graph (x.F.energy.mult f) ((x.J.trans x.energyMap) v) ((x.J.trans x.energyMap) w)) := by
  refine ⟨fun t v => ?_, fun _ hf => Spectral.transportGraph (chargeTransport m) hf,
    fun _ hf v w => Spectral.transportGraph (energyTransport m) hf (m.field v) (m.field w)⟩
  exact (m.spectral.apply_symm_apply _).trans (b.free.time t _)

variable (f : Factors (h.realized hc a o))

theorem assigned (he : m.spectral = f.particle.symm.trans f.radial)
    (hj : m.field = f.finalMap) : Assigned (h.realized hc a o) f :=
  ⟨he, hj, h.injections hc a o, h.forward, h.backward⟩

/-- Apply the all-site estimates to the geometric series, then use the reduction at the
given factors. This projection is independent of the clock chart. -/
theorem principal (he : m.spectral = f.particle.symm.trans f.radial)
    (hj : m.field = f.finalMap) :
    let x := h.realized hc a o
    (ScalarContinuum x ∧ installedArrays x ∧ Assigned x f) ∧ BothTests x ∧
    (∀ s, FixedDegreeLimit x.Q.cutoff s ∧ GroundAt x.Q.cutoff s) ∧
    DegreeFirst x.Q.cutoff x.C x.Q.embed := by
  let x := h.realized hc a o
  have fit := h.fitted hc a o
  exact ⟨(fixedFactors x f).mpr ⟨fit, h.assigned hc a o f he hj⟩, testsOfFit fit,
    fun s => ⟨fit.iterated.2.1 s, (twoRemovals fit).1 s⟩, fit.iterated⟩

/-- The stopped fit has the same end identification and cut Weyls,
but uses J_stop, its own graph estimates and its own fit. -/
theorem stopped
    (hs : MapLaws b ⟨f.stopped, m.spectral⟩)
    (as : Approximation c (hs.onCut.continuum hc)) (os : OperatingData b.H) :
    let x := h.realized hc a o
    let y := hs.realized hc as os
    StoppedComparison x y f (LinearIsometryEquiv.refl ℂ _) ∧
    (∀ t v, y.wait t v = x.wait t v) ∧ (∀ v, y.J.symm v = f.stopped.symm v) ∧
    IdentityInjections y ∧ BothTests y ∧ afterAssignment x f := by
  have fit := hs.fitted hc as os
  have stoppedFit : StoppedComparison (h.realized hc a o) (hs.realized hc as os) f
      (LinearIsometryEquiv.refl ℂ _) :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fit⟩
  exact ⟨stoppedFit, fun _ _ => rfl, fun _ => rfl, hs.injections hc as os,
    testsOfFit fit, _, _, stoppedFit, fun _ _ => rfl, fun _ => rfl⟩

end MapLaws

/-- The auxiliary pair collision has its own witness and the original
mark flag. Extract only what its separate comparison actually supplies. -/
theorem pairFit {A : CollisionData} (h : PairComparison (c := c) A) :
    ∃ y : Realized c, BothTests y ∧ installedArrays y ∧
      DegreeFirst y.Q.cutoff y.C y.Q.embed ∧ IdentityInjections y ∧
      ∃ (p : Packets y) (g : Factors y), GeneratorLaw p A false ∧ CompleteWaves p g := by
  obtain ⟨y, fit, inj, p, g, law, waves, _⟩ := h
  exact ⟨y, testsOfFit fit, installedOfLimits (fun i j => (fit.finite i j).2.1),
    fit.iterated, inj, p, g, law, waves⟩

end QG.Witness
