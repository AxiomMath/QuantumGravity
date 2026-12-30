import QG.Cutoffs.BandMatch
import QG.Cutoffs.OrderDemand

/-! Joint number graph and operator norm estimates on the original
count rectangles. The choices of the series, strengths and degrees
on the two sides may differ. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel Oscillator QG.Approximation

variable {c : Constants} {L : Bands} {P P' : WeightedAxes} {t t' : Counts → Demand}
    {m m' : ℕ → ℕ} {ε : ℝ}

/-- Include the arriving bare polynomial and every subsequent
bare degree as well as all levels of the actual regulator. -/
def sampledOutcome (b : TestedSeries c P L t m) (a : Site) (x : Outcome (siteSpace a)) : Prop :=
  (∃ d, Even d ∧ b.series.threshold a.g a.s ≤ d ∧ x = outcome (b.bare a d)) ∨
    ∃ l, allowedAt b.series.threshold a l ∧ x = outcome (b.data.regulator.law a l)

theorem countReference (b : TestedSeries c P L t m) (ht : ExhaustsGraphs t)
    (j : ℕ) (v : WordTest) (he : 0 < ε) :
    ∀ᶠ a in siteTail j, ∀ x, sampledOutcome b a x → ∀ u, CoversTest v u →
      Charge c.quantum (coordinates (a.g+a.s)) u x (outcome (bandLaw c P L a)) ε := by
  filter_upwards [ht.onSites j v he] with a ha x hx u hu
  have hv := ha.2.1.trans hu
  have hl : (t (counts a)).ε ≤ ε := by
    linarith only [ha.2.2,(t (counts a)).accuracy]
  rcases hx with ⟨d,hd,hi,rfl⟩ | ⟨l,hl',rfl⟩
  · exact chargeRestrict (bareReference b ha.1 hd hi) hv hl
  · exact chargeRestrict (levelReference b ha.1 hl') hv hl

theorem countComparison (b : TestedSeries c P L t m) (b' : TestedSeries c P' L t' m')
    (ht : ExhaustsGraphs t) (ht' : ExhaustsGraphs t') (j : ℕ) (v : WordTest) (he : 0 < ε) :
    ∀ᶠ a in siteTail j, ∀ x y, sampledOutcome b a x → sampledOutcome b' a y →
      ∀ u, CoversTest v u → Charge c.quantum (coordinates (a.g+a.s)) u x y ε := by
  filter_upwards [countReference b ht j v (half_pos he),
    countReference b' ht' j v (half_pos he)] with a h h' x y hx hy u hu
  have hr := chargeReference P (bandModel c P' L a).benchmark (h' y hy u hu)
  have hs := (h x hx u hu).trans ⟨(abs_sub_comm ..).trans_le hr.bottom,hr.products.symm⟩
  rwa [add_halves] at hs

end QG.Cutoffs
