import QG.Cutoffs.SiteTail
import QG.Approximation.FiniteNets.SampleBounds
import QG.Approximation.Regulators.Demand

/-! Independent growth on the two count tails. Only precision,
word length and sample radius enter the placement argument. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel QG.Approximation

structure Exhausts (t : Counts → Demand) : Prop where
  tolerance : Tendsto (fun A => (t A).ε) countTail (𝓝 0)
  length : Tendsto (fun A => (t A).k) countTail atTop
  radius : Tendsto (fun A => (t A).R) countTail atTop

def fullDemand (A : Counts) : Demand :=
  ⟨largeTest A.index,(A.index : ℝ)⁻¹,inv_pos.mpr (Nat.cast_pos.mpr A.pos)⟩

theorem fullExhausts : Exhausts fullDemand := by
  have hr := (tendsto_natCast_atTop_atTop (R := ℝ)).comp countIndexLimit
  exact ⟨tendsto_inv_atTop_zero.comp hr,countIndexLimit,hr⟩

variable {t : Counts → Demand} {J : ℕ → ℕ → ℕ} {bg bs n : ℕ}
    {K : Set (Sample n)} {ε : ℝ}

theorem Exhausts.covers (h : Exhausts t) (hbar : ℝ) (w : Mixed n)
    (hK : IsCompact K) (hε : 0 < ε) :
    ∀ᶠ i in Setting.removal bg bs J,
      let A := counts (site i)
      InBox (site i) (A.index+1) ∧ (t A).ε < ε ∧ w.length ≤ (t A).k ∧
        ∀ z ∈ K, sampleSize hbar z ≤ (t A).R := by
  obtain ⟨r,hr⟩ := sampleBound hbar hK
  have hc : Tendsto (fun i : Setting bg bs J => counts (site i))
      (Setting.removal bg bs J) countTail := countsLimit
  filter_upwards [assignedEventually,hc.eventually (h.tolerance.eventually (gt_mem_nhds hε)),
    hc.eventually (h.length.eventually (eventually_ge_atTop w.length)),
    hc.eventually (h.radius.eventually (eventually_ge_atTop (r:ℝ)))] with i ha ht hw hz
  exact ⟨ha,ht,hw,fun z h => (hr z h).trans hz⟩

end QG.Cutoffs
