import QG.Witness.MeasuredModel
import QG.Witness.ShapeDynamics

/-! Bounded words on the actual trial models at record-dependent
dates, with the adjoint of every letter. -/

noncomputable section
open MeasureTheory
namespace QG.Witness
open ScalarModel Cutoffs Recognition QG.Approximation

variable {Y : Type} [MeasurableSpace Y] {H : Hilbert} {hbar : ℝ}
    {D : Y → Dynamics H hbar} {u : Y → H.E}

namespace MeasuredModel
variable (h : MeasuredModel D)
include h

theorem fixed (a : Letter Label) (hu : StronglyMeasurable u) :
    StronglyMeasurable fun y => letterOp (D y) a (u y) := by
  cases a with
  | disp z => exact h.kick (z := fun _ => z) stronglyMeasurable_const hu
  | wait t => exact h.wait (t := fun _ => t) stronglyMeasurable_const hu

variable {n : ℕ} {t : Y → Fin n → ℝ}

theorem letter (a : BoundedLetter n) (ht : StronglyMeasurable t) (hu : StronglyMeasurable u) :
    (StronglyMeasurable fun y => a.eval (D y) (t y) (u y)) ∧
      StronglyMeasurable fun y => (a.eval (D y) (t y)).adjoint (u y) := by
  induction a with
  | fixed e =>
    refine ⟨h.fixed e hu,?_⟩
    change StronglyMeasurable fun y => (letterOp (D y) e).adjoint (u y)
    simp only [adjLetter]
    exact h.fixed (-e) hu
  | date i =>
    have hm := (continuous_apply i).comp_stronglyMeasurable ht
    refine ⟨h.wait hm hu,?_⟩
    simp only [dateAdj]
    exact h.wait hm.neg hu
  | energy f hf hb =>
    refine ⟨h.energy hf hb hu,?_⟩
    change StronglyMeasurable fun y => ((D y).energy.bounded f).adjoint (u y)
    simp only [boundedAdj _ hb]
    exact h.energy hf.star (bbStar hb) hu
  | field z f hf hb =>
    refine ⟨h.field z hf hb hu,?_⟩
    change StronglyMeasurable fun y => (((D y).field z).bounded f).adjoint (u y)
    simp only [boundedAdj _ hb]
    exact h.field z hf.star (bbStar hb) hu
  | adj a ih =>
    refine ⟨ih.2,?_⟩
    change StronglyMeasurable fun y => (a.eval (D y) (t y)).adjoint.adjoint (u y)
    simp only [ContinuousLinearMap.adjoint_adjoint]
    exact ih.1

theorem word (w : List (BoundedLetter n)) (ht : StronglyMeasurable t) (hu : StronglyMeasurable u) :
    StronglyMeasurable fun y => boundedWord (D y) w (t y) (u y) := by
  induction w with
  | nil => exact hu
  | cons a w ih => exact (h.letter a ht ih).1

end MeasuredModel

variable {c : Constants} {P : WeightedAxes} {L : Bands} {t : Counts → Demand}
    {m : ℕ → ℕ} (b : TestedSeries c P L t m) (A : Counts) {g s : ℕ}
    {θ : Y → Box g s} {w : Y → Wall} {d : Y → Option ℕ}

theorem measuredModel (hθ : Measurable θ) (hw : Measurable w)
    (hd : ∀ n, MeasurableSet {y | d y = n}) :
    MeasuredModel fun y => (modelAt b A (θ y) ((d y).map (·,w y))).dyn := by
  let O := fun y => modelAt b A (θ y) ((d y).map (·,w y))
  have hs := measuredData b A hθ hw hd
  have hr : StronglyMeasurable fun y => ScalarModel.resolvent (O y) := hs.fst
  have hb : StronglyMeasurable fun y => (O y).bottom := hs.snd.fst
  exact ⟨hs.snd.snd,measuredKick b A hθ,measuredFlight (O := O) hr hb,
    measuredEnergy (O := O) hr hb,fun z {_} {_} => measuredField b A hθ z⟩

end QG.Witness
