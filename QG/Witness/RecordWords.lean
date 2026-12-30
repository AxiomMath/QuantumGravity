import QG.Witness.RecordLevels
import QG.Witness.Flags
import QG.Recognition.JointReadings

/-! On the actual idle column of a reached input compare the
registered word and its continuum value. Both the dates and the
model may depend measurably on the retained record. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Witness
open ScalarModel Cutoffs Recognition QG.Approximation

variable {Y R : Type} [MeasurableSpace Y] {H : Hilbert} {hbar : ℝ} {n : ℕ}

theorem measuredIdle [Countable R] {x : Y → Idle H R} :
    StronglyMeasurable x ↔ ∀ i, StronglyMeasurable fun y => x y i := by
  classical
  constructor
  · intro hx i
    have hm := (idleAxis H i).adjoint.continuous.comp_stronglyMeasurable hx
    simpa only [Function.comp_def,idleAxisAdjoint] using hm
  intro hx
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun s y => finitePart s (x y)) (fun s => ?_)
    (tendsto_pi_nhds.mpr fun y => lp.hasSum_single ENNReal.ofNat_ne_top (x y))
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (idleAxis H i).continuous.comp_stronglyMeasurable (hx i)

theorem jointWord (C : Continuum hbar) (w : List (BoundedLetter n)) :
    Continuous fun p : (Fin n → ℝ) × C.H.E => boundedWord C.D w p.1 p.2 := by
  obtain ⟨M,_,hb⟩ := wordBound hbar w
  apply continuous_iff_continuousAt.mpr
  intro p
  have hr (x : C.H.E) := ((wordContinuous C w x).comp continuous_fst).tendsto p
  have he := movingInput (A := fun q : (Fin n → ℝ) × C.H.E => boundedWord C.D w q.1)
    (B := boundedWord C.D w p.1) (fun q => hb C.H C.D q.1) hr (continuous_snd.tendsto p)
  exact he

variable {c : Constants} {C : Continuum c.hbar} {P : WeightedAxes} {L : Bands}
    {t : Counts → Demand} {m : ℕ → ℕ} {g s : ℕ} {A : Counts}
    (b : TestedSeries c P L t m) {V : SiteMap C.H}

def registeredError (C : Continuum c.hbar) (V : SiteMap C.H) (w : List (BoundedLetter n))
    (i : LevelSetting g s b.series.threshold) (p : Fin n → ℝ) : Op C.H :=
  wordError (levelArray b.data.regulator g s) C
    (fun a => (V (site a.setting)).toLinearIsometry) w i p

variable (B : BorelPlacement V) (k : RecordLevel Y g s b.series.threshold A)
    (w : List (BoundedLetter n)) {p : Y → Fin n → ℝ}
include B

theorem measuredError (hp : StronglyMeasurable p) {u : Y → C.H.E}
    (hu : StronglyMeasurable u) :
    StronglyMeasurable fun y => registeredError b C V w (k.index y) (p y) (u y) := by
  have hm := (jointWord C w).comp_stronglyMeasurable (hp.prodMk hu)
  have he (y : Y) : registeredError b C V w (k.index y) (p y) (u y) =
      V (A.box (k.shape y))
        (boundedWord (modelAt b A (k.shape y) (k.level y)).dyn w (p y)
          ((V (A.box (k.shape y))).symm (u y))) -
      boundedWord C.D w (p y) (u y) :=
    congrArg (fun x => x - boundedWord C.D w (p y) (u y)) (carryApply (V (A.box (k.shape y)))
      (boundedWord (modelAt b A (k.shape y) (k.level y)).dyn w (p y)) (u y))
  simp only [he]
  exact (RecordLevel.word b k B w hp hu).sub hm

theorem measuredIdleError [Countable R] (hp : StronglyMeasurable p) {u : Y → Idle C.H R}
    (hu : StronglyMeasurable u) :
    StronglyMeasurable fun y => amplify R (registeredError b C V w (k.index y) (p y)) (u y) :=
  measuredIdle.mpr fun i => measuredError b B k w hp (measuredIdle.mp hu i)

theorem reachedIdleError [Countable R] (hp : StronglyMeasurable p)
    {u : Y → Idle C.H R} {μ : Measure Y} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun y => amplify R (registeredError b C V w (k.index y) (p y)) (u y)) μ := by
  refine (measuredIdleError b B k w hp hu.stronglyMeasurable_mk).aestronglyMeasurable.congr ?_
  filter_upwards [hu.ae_eq_mk] with y hy
  rw [hy]

end QG.Witness
