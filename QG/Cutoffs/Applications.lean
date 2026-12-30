import QG.Approximation.GramKernels.CalibratedLists
import QG.Cutoffs.CountEnergy
import QG.Cutoffs.Prepared
import QG.Cutoffs.TrialCounts

/-! Theorem 2(ii)–(iii) · Fix the continuum, axes, signed bands and site unitaries before
the derivative floors. The two choices of continuum use their own comparison series. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction QG.Approximation Boson Witness

variable {c : Constants} {H : Hilbert} {Z : Values H} {F : TestLists}
    {P : WeightedAxes} {m : ℕ → ℕ} {L : Bands} {t : Counts → Demand}

/-- The fixed-site and count assertions refer to exactly the
regulator of b. The placement may include a final field map. -/
structure CutoffLimits (b : TestedSeries c P L t m) (C : Continuum c.hbar)
    (U : Placement b.data.regulator C) : Prop where
  fit : FullFit b.data.regulator C U
  energy : EnergyCounts b.data.regulator C U
  fixed : ∀ a, let R := b.data.regulator
    FixedDegreeLimit R a ∧ GroundAt R a ∧ (R.law a none).dyn.simple ∧
    Tendsto (fun d => resolvent (R.law a (some d))) (degreeTail a R.series)
      (𝓝 (resolvent (R.law a none))) ∧
    Tendsto (fun d => groundProjection (R.law a (some d)).dyn) (degreeTail a R.series)
      (𝓝 (groundProjection (R.law a none).dyn))
  joint : ∀ g s, let A := levelArray b.data.regulator g s
    AllLevels b.data.regulator C U g s ∧ Tests A C.kernel C.extended ∧
      Tendsto (fun i => (A.osc i).bottom) A.grid.tail (𝓝 0)
  trials : ∀ g s, let A := levelArray b.data.regulator g s
    let V := fun i : A.grid.Index => U (site i.setting)
    let v := fun i : A.grid.Index => refVector (p := b.plan) (L.permanent c).ref (site i.setting)
    let y := fun i => groundProjection (A.osc i).dyn (v i)
    Tendsto (fun i => V i (v i)) A.grid.tail (𝓝 C.D.S.vacuum) ∧
    Tendsto (fun i => V i (y i)) A.grid.tail (𝓝 C.D.S.vacuum) ∧
    Tendsto (fun i => ‖y i‖) A.grid.tail (𝓝 1)

theorem selectionLimits (S : Selected c P Z F) (b : TestedSeries c P S.bands S.request m)
    {C : Continuum c.hbar} {U : Placement b.data.regulator C}
    (hf : FullFit b.data.regulator C U) : CutoffLimits b C U := by
  refine ⟨hf,(testedData b).energyCounts hf,(chosenSites b.toChosenSeries).2.2.2.2,?_,
    trialCounts b (selectedDemand S).tolerance hf⟩
  intro g s
  have hl := allLevelsOfFit hf g s
  exact ⟨hl,hl.simultaneous.2.2.2.2,
    chosenBottom b.toChosenSeries g s ((selectedScale S).comp countsLimit)⟩

def calibratedSeries (S : Selected c (interpolating_axes c).choose Z F) (floor : ℕ → ℕ) :
    TestedSeries c (interpolating_axes c).choose S.bands S.request floor :=
  ((interpolating_axes c).choose_spec.tested S.bands S.request floor).some

def freeSelection (c : Constants) :
    Selected c (interpolating_axes c).choose (Boson.values c) (free_matrices c).choose.samples :=
  (free_prepares c _).select.some

def freeApproximation (c : Constants) (floor : ℕ → ℕ) :
    Construction.Approximation c (Boson.continuum c) :=
  let S := freeSelection c
  preparedApproximation S (calibratedSeries S floor) (selectedDemand S).toExhausts (Boson.runs c)

theorem freeLimits (c : Constants) (floor : ℕ → ℕ) :
    let S := freeSelection c
    let b := calibratedSeries S floor
    let A := freeApproximation c floor
    A.operators.regulator = b.data.regulator ∧ A.place = S.here ∧
      CutoffLimits b (Boson.continuum c) S.here :=
  ⟨rfl,rfl,selectionLimits (freeSelection c) _ (freeApproximation c floor).fit⟩

variable {J : Identification completedHilbert} (h : MapLaws (elementaryBoundary c) J)

def cutSelection :
    Selected c (interpolating_axes c).choose (prescribedActions h.onCut).values
      (prescribed_matrices h).choose.samples :=
  (prescribed_prepares h _).select.some

/-- Prepare at the cut with the energy pulled back along
J.field.trans J.spectral. -/
def cutApproximation (floor : ℕ → ℕ) :
    Construction.Approximation c (h.onCut.continuum (Boson.cutPowerCore c)) :=
  let S := cutSelection h
  preparedApproximation S (calibratedSeries S floor) (selectedDemand S).toExhausts
    (prescribedActions h.onCut).runs

def prescribedApproximation (floor : ℕ → ℕ) :
    Construction.Approximation c (h.continuum (Boson.cutPowerCore c)) :=
  moveApproximation (h.cutIntertwines (Boson.cutPowerCore c)) (cutApproximation h floor)

/-- The same full Hilbert spaces, law and trial at every site.
Only the continuum coordinates change between cut and physical fits. -/
theorem prescribedLimits (floor : ℕ → ℕ) :
    let S := cutSelection h
    let b := calibratedSeries S floor
    let A := cutApproximation h floor
    let B := prescribedApproximation h floor
    GraphControl (fock c.hbar).energy (J.field.trans J.spectral) ∧
    GraphControl (fock c.hbar).energy (J.field.trans J.spectral).symm ∧
    A.operators.regulator = b.data.regulator ∧ A.place = S.here ∧
    B.operators.regulator = b.data.regulator ∧ B.place = (fun a => (S.here a).trans J.field) ∧
    CutoffLimits b (h.onCut.continuum (Boson.cutPowerCore c)) S.here ∧
    CutoffLimits b (h.continuum (Boson.cutPowerCore c)) B.place := by
  intro S b A B
  exact ⟨h.forward,h.backward,rfl,rfl,rfl,rfl,selectionLimits S b A.fit,selectionLimits S b B.fit⟩

end QG.Cutoffs
