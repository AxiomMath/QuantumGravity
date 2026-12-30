import QG.Cutoffs.ReferenceGraphs
import QG.Cutoffs.TestedLevels

/-! The comparison against the fixed band dynamics, including the bare laws. The same band
data work through further changes of the series, schedule, walls or requested number power.
-/

noncomputable section
namespace QG.Cutoffs
open ScalarModel Oscillator QG.Approximation

variable {c : Constants} {L : Bands} {a : Site} {P : WeightedAxes}
    {x y : Outcome (oscillatorSpace (a.g+a.s))} {u : WordTest} {ε : ℝ}

theorem chargeReference (P : WeightedAxes)
    (hx : (L.input (counts a)).Benchmark c (L.δ (counts a)) (siteParameters a) x)
    (h : Charge c.quantum (coordinates (a.g+a.s)) u y x ε) :
    Charge c.quantum (coordinates (a.g+a.s)) u y (outcome (bandLaw c P L a)) ε := by
  let z := outcome (bandLaw c P L a)
  have hb := (bandModel c P L a).benchmark
  have he : z.energy.operator = x.energy.operator := benchmarkOperator P hx
  have hv : z.vacuum = x.vacuum := hb.vacuum.trans hx.vacuum.symm
  change Charge _ _ _ _ z _
  refine ⟨?_,h.products.nonneg,?_,?_⟩
  · rw [show z.bottom = x.bottom from hb.bottom.trans hx.bottom.symm]
    exact h.bottom
  · intro B p hl hr
    rw [hv,sameProducts _ _ _ he]
    exact h.products.ground B p hl hr
  intro B p hl hr v
  rw [sameProducts _ _ _ he]
  exact h.products.regular B p hl hr v

variable {t : Counts → Demand} {m : ℕ → ℕ} (b : TestedSeries c P L t m)
    (ha : InBox a ((counts a).index+1)) {l : Level} (hl : allowedAt b.series.threshold a l)

include ha

theorem bareReference {d : ℕ} (hd : Even d) (hi : b.series.threshold a.g a.s ≤ d) :
    let u := t (counts a)
    Charge c.quantum (coordinates (a.g+a.s)) u.toWordTest
      (outcome (b.bare a d)) (outcome (bandLaw c P L a)) u.ε := by
  obtain ⟨_,hx,h,_⟩ := benchmarkLevels b ha
  exact chargeReference P hx (h d hd hi)

include hl

theorem levelReference :
    let u := t (counts a)
    Charge c.quantum (coordinates (a.g+a.s)) u.toWordTest
      (outcome (b.data.regulator.law a l)) (outcome (bandLaw c P L a)) u.ε := by
  obtain ⟨_,hx,_,h⟩ := benchmarkLevels b ha
  exact chargeReference P hx (h l hl)

theorem levelGround :
    dist (b.data.regulator.law a l).dyn.S.vacuum (bandLaw c P L a).dyn.S.vacuum ≤
      (t (counts a)).ε := by
  have h := (levelReference b ha hl).products
  obtain ⟨_,_,hv,hw,hb⟩ := h.ground (P.basis a) [] (Nat.zero_le _) (by simp [BoundedProduct])
  dsimp only [productGraph,outcome] at hv hw
  erw [dist_eq_norm,hv,hw]
  exact hb.norm

variable {n : ℕ} {w : Mixed n} {z : Sample n}
    (hw : w.length ≤ (t (counts a)).k) (hz : sampleSize c.hbar z ≤ (t (counts a)).R)

include hw hz

theorem levelWord :
    dist ((testedData b).atLevel a l n w z) (bandColumns c P L a n w z) ≤
      (t (counts a)).ε := by
  rw [← (testedData b).computedAt hl]
  exact (levelReference b ha hl).values _ hw (sample_bounded _ hz w)

theorem levelGraph {k : ℕ} (hk : k ≤ (t (counts a)).m) :
    ∃ v, Graph (numberOp c.quantum (coordinates (a.g+a.s)) k)
      ((show (oscillatorSpace (a.g+a.s)).E from (testedData b).atLevel a l n w z) -
        bandColumns c P L a n w z) v ∧
      ‖v‖ ≤ (t (counts a)).ε := by
  rw [← (testedData b).computedAt hl]
  exact (levelReference b ha hl).graph _ hw (sample_bounded _ hz w) hk

end QG.Cutoffs
