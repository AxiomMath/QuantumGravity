import QG.Cutoffs.DegreeCharge
import QG.Cutoffs.OrderDemand

/-! The second list of charges starts at the original threshold itself. It couples every
pair of allowed levels independently of the primary demands on the band comparison. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel QG.Approximation Oscillator

variable {c : Constants} {L : Bands} {P : WeightedAxes} {t : Counts → Demand}
    {m : ℕ → ℕ} {a : Site} {l l' : Level} (b : TestedSeries c P L t m)

theorem atOriginal (h : allowedAt b.series.threshold a l) :
    allowedAt (fun _ _ => b.degrees.J (counts a).index) a l := by
  rw [show b.series.threshold = b.degrees.threshold from b.built.padded.threshold] at h
  exact h

theorem originalCharge (ha : InBox a ((counts a).index+1))
    (h : allowedAt b.series.threshold a l) (h' : allowedAt b.series.threshold a l') :
    Charge c.quantum (coordinates (a.g+a.s)) (largeTest ((counts a).index+1))
      (outcome (b.data.regulator.law a l)) (outcome (b.data.regulator.law a l'))
      (dyadic (counts a).index) :=
  degreeCharge b le_rfl ha (atOriginal b h) (atOriginal b h')

theorem coversOriginal (g s : ℕ) (J : ℕ → ℕ → ℕ) (v : WordTest) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in Setting.removal g s J,
      let k := (counts (site i)).index
      InBox (site i) (k+1) ∧ CoversTest (largeTest (k+1)) v ∧ dyadic k < ε := by
  have hc := countsLimit (bg := g) (bs := s) (J := J)
  have ht : ∀ᶠ A in countTail, dyadic A.index < ε :=
    (dyadicZero.comp countIndexLimit).eventually (gt_mem_nhds he)
  filter_upwards [assignedEventually,hc.eventually (fullGraphs.coversTest v),
    hc.eventually ht] with i ha hv hi
  exact ⟨ha,(largerTest (Nat.le_succ _)).trans hv,hi⟩

theorem restrictOriginal (v : WordTest) {ε : ℝ}
    (ha : InBox a ((counts a).index+1))
    (hv : CoversTest (largeTest ((counts a).index+1)) v) (he : dyadic (counts a).index < ε)
    (l l' : Level) (hl : allowedAt b.series.threshold a l) (hl' : allowedAt b.series.threshold a l')
    (u : WordTest) (hu : CoversTest v u) :
    Charge c.quantum (coordinates (a.g+a.s)) u
      (outcome (b.data.regulator.law a l)) (outcome (b.data.regulator.law a l')) ε :=
  chargeRestrict (originalCharge b ha hl hl') (hv.trans hu) he.le

theorem countLevels (g s : ℕ) (v : WordTest) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in Setting.removal g s b.series.threshold, ∀ l l',
      allowedAt b.series.threshold (site i) l → allowedAt b.series.threshold (site i) l' →
      ∀ u, CoversTest v u →
        Charge c.quantum (coordinates ((site i).g+(site i).s)) u
          (outcome (b.data.regulator.law (site i) l))
          (outcome (b.data.regulator.law (site i) l')) ε :=
  (coversOriginal g s b.series.threshold v he).mono fun i hi =>
    restrictOriginal b v (a := site i) hi.1 hi.2.1 hi.2.2

end QG.Cutoffs
