import QG.Approximation.Regulators.ActiveModels
import QG.Approximation.FiniteNets.SampleBounds
import QG.Approximation.Regulators.ReadProduct

/-! The finite tests, including the empty word. One threshold works throughout a compact
set of samples, a full fixed-count shape box and every wall strength. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {c : Constants} {P : WeightedAxes} {t : Counts → Demand}
    {m : ℕ → ℕ} {L : Bands} {s : Site} {i n d : ℕ}

namespace TestedSeries

variable (b : TestedSeries c P L t m)

def before (s : Site) (d : ℕ) : Cutoffs.Values (b.plan.H s) :=
  computed c.quantum (P.basis s) (coordinates (s.g+s.s)) (outcome (b.bare s d))

theorem after (s : Site) (hd : Even d) (w : Wall) :
    computed c.quantum (P.basis s) (coordinates (s.g+s.s)) (outcome (b.sealedAt s d w)) =
      b.visits.values s (d,w) :=
  computed_run (b.visits.runs s d hd w) (b.visits.model s d hd w).displacement
    (b.visits.model s d hd w).field

theorem finite_step (ha : (counts s).index ≤ i) (hs : InBox (i+1) s)
    (hl : b.degrees.J i < d) (hu : d ≤ b.degrees.J (i+1)) (hd : Even d)
    (l : Cutoffs.Mixed n) (hw : l.length ≤ i) (z : Cutoffs.Sample n)
    (hz : sampleSize c.hbar z ≤ i) :
    dist (b.before s (b.degrees.J i) n l z) (b.before s d n l z) ≤ Cutoffs.dyadic (i+1) := by
  rw [dist_comm]
  have hb := (b.step_charge ha hs hl hu hd).2
  have hr := hz.trans (Nat.cast_le.mpr (Nat.le_succ i))
  exact (hb.values (P.basis s) (hw.trans (Nat.le_succ _))
    (sample_bounded _ hr l)).trans (half_le_self (dyadic_pos _).le)

theorem finite_wall (ha : (counts s).index ≤ i) (hs : InBox (i+1) s)
    (hl : b.degrees.J i < d) (hd : Even d) (w : Wall)
    (l : Cutoffs.Mixed n) (hw : l.length ≤ i) (z : Cutoffs.Sample n)
    (hz : sampleSize c.hbar z ≤ i) :
    dist (b.before s d n l z) (b.visits.values s (d,w) n l z) ≤ Cutoffs.dyadic d := by
  rw [dist_comm,← b.after s hd w]
  have hb := (b.wall_charge hd ((b.degrees.increasing.monotone ha).trans hl.le)
    (hs.mono (Nat.succ_le_succ (b.degrees.stage_ge hl.le))) w).2
  have hi := (b.degrees.increasing.id_le i).trans hl.le
  exact (hb.values (P.basis s) (hw.trans hi)
    (sample_bounded _ (hz.trans (Nat.cast_le.mpr hi)) l)).trans (half_le_self (dyadic_pos _).le)

def blocks : Cutoffs.FiniteBlocks b.visits b.visits.values where
  bare := b.before
  tests g s j _ n w K hK := by
    obtain ⟨k,hk⟩ := sampleBound c.hbar hK
    refine ⟨max (max (countIndex g s) j) (max k w.length),fun a hg hs ha => ?_⟩
    subst g s
    constructor
    · exact fun _ _ => b.degrees.even _
    · intro i hi d hl hu hd z hz
      obtain ⟨hij,hkw⟩ := max_le_iff.mp hi
      exact b.finite_step (le_of_max_le_left hij) (InBox.mono ha
        ((le_of_max_le_right hij).trans (Nat.le_succ _))) hl hu hd w (le_of_max_le_right hkw)
        z ((hk z hz).trans (Nat.cast_le.mpr (le_of_max_le_left hkw)))
    intro i hi d hl _ hd u z hz
    obtain ⟨hij,hkw⟩ := max_le_iff.mp hi
    exact b.finite_wall (le_of_max_le_left hij) (InBox.mono ha
      ((le_of_max_le_right hij).trans (Nat.le_succ _))) hl hd u w (le_of_max_le_right hkw)
      z ((hk z hz).trans (Nat.cast_le.mpr (le_of_max_le_left hkw)))

end TestedSeries

end QG.Approximation
