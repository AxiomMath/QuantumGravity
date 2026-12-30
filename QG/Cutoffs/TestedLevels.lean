import QG.Cutoffs.ClosedCharge
import QG.Cutoffs.Chosen
import QG.Approximation.Regulators.FullDegrees

/-! One comparison per assigned site in the finite plan. Use the original threshold even
when the finite levels and the entire law are compared with one another. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction Oscillator QG.Approximation

def allowedAt (J : ℕ → ℕ → ℕ) (a : Site) (l : Level) : Prop :=
  l = none ∨ ∃ d w, Even d ∧ J a.g a.s ≤ d ∧ l = some (d,w)

variable {c : Constants} {p : Plan c} {a : Site} {l : Level}

theorem RadialData.runsAt (I : RadialData p) (h : allowedAt p.series.threshold a l) :
    Runs (I.regulator.law a l).dyn (I.atLevel a l) := by
  rcases h with rfl | ⟨d,w,hd,hi,rfl⟩
  · exact (I.atSite a).1
  · exact I.finiteRuns a d hd hi w

theorem RadialData.computedAt (I : RadialData p) (h : allowedAt p.series.threshold a l) :
    computed c.quantum (p.basis a) (p.coordinates a) (outcome (I.regulator.law a l)) =
      I.atLevel a l := by
  funext n w z
  exact computed_eq (computedAtSite I.regulator a l (I.runsAt h) w z)

variable {P : WeightedAxes} {L : Bands} {t : Counts → Demand}
    {m : ℕ → ℕ} (b : TestedSeries c P L t m)

abbrev testedData := chosenData b.toChosenSeries

theorem testedRegulator : (testedData b).regulator = b.data.regulator := rfl

theorem testedVisits : (testedData b).visits = b.visits := rfl

theorem benchmarkLevels (ha : InBox a ((counts a).index+1)) :
    let A := counts a
    ∃ x, (L.input A).Benchmark c (L.δ A) (siteParameters a) x ∧
      (∀ d, Even d → b.series.threshold a.g a.s ≤ d →
        Charge c.quantum (coordinates (a.g+a.s)) (t A).toWordTest
          (outcome (b.bare a d)) x (t A).ε) ∧
      ∀ l, allowedAt b.series.threshold a l →
        Charge c.quantum (coordinates (a.g+a.s)) (t A).toWordTest
          (outcome (b.data.regulator.law a l)) x (t A).ε := by
  intro A
  let I := testedData b
  obtain ⟨x,hx,h⟩ := b.benchmark (s := a) ha
  have hj : b.degrees.J A.index = b.series.threshold a.g a.s :=
    (congrFun (congrFun b.built.threshold a.g) a.s).symm
  refine ⟨x,hx,fun d hd hi => (h d hd (hj.le.trans hi)).1,?_⟩
  have hf (d : ℕ) (hd : Even d) (hi : b.series.threshold a.g a.s ≤ d) (w : Wall) :
      Charge c.quantum (coordinates (a.g+a.s)) (t A).toWordTest
        (outcome (I.regulator.law a (some (d,w)))) x (t A).ε := by
    rw [show I.regulator.law a (some (d,w)) = b.sealedAt a d w from b.data.wallEq a hd w]
    exact (h d hd (hj.le.trans hi)).2 w
  rintro _ (rfl | ⟨d,w,hd,hi,rfl⟩)
  · exact I.closedCharge (a := a) (degreeEventually.mpr ⟨0,fun d _ => hf d⟩)
  · exact hf d hd hi w

theorem twoLevels (ha : InBox a ((counts a).index+1)) {l' : Level}
    (h : allowedAt b.series.threshold a l) (h' : allowedAt b.series.threshold a l') :
    let u := t (counts a)
    Charge c.quantum (coordinates (a.g+a.s)) u.toWordTest
      (outcome (b.data.regulator.law a l)) (outcome (b.data.regulator.law a l')) (2*u.ε) := by
  obtain ⟨_,_,_,hc⟩ := benchmarkLevels b ha
  intro u
  rw [two_mul]
  exact (hc l h).trans ⟨(abs_sub_comm ..).trans_le (hc l' h').bottom,
    (hc l' h').products.symm⟩

theorem testedLimits (c : Constants) :
    ∃ P, Interpolates P c ∧ ∀ L t m, ∃ b : TestedSeries c P L t m,
      let R := b.data.regulator
      ProjectionControl R ∧ DegreeEstimates R ∧
      (∀ a, FixedDegreeLimit R a ∧ GroundAt R a ∧ (R.law a none).dyn.simple) ∧
      ∀ a, InBox a ((counts a).index+1) → ∀ l l',
        allowedAt b.series.threshold a l → allowedAt b.series.threshold a l' →
          let u := t (counts a)
          Charge c.quantum (coordinates (a.g+a.s)) u.toWordTest
            (outcome (R.law a l)) (outcome (R.law a l')) (2*u.ε) := by
  obtain ⟨P,hP,h⟩ := tested_series c
  refine ⟨P,hP,fun L t m => ?_⟩
  obtain ⟨b⟩ := h L t m
  let I := testedData b
  exact ⟨b,I.operators.controls,I.degree,
    fun a => ⟨(I.site a).2,(I.limits a).2.2,(I.site a).1⟩,
    fun _ ha _ _ => twoLevels b ha⟩

end QG.Cutoffs
