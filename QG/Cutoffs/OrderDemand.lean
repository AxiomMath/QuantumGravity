import QG.Cutoffs.ChargeOrder
import QG.Cutoffs.DemandLimit

/-! The strong column test covers a countable family of sample
bounds. The mixed graph and operator estimates also need increasing
output powers and right damping exponents tending to zero. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel QG.Approximation

structure ExhaustsGraphs (t : Counts → Demand) : Prop extends Exhausts t where
  power : Tendsto (fun A => (t A).m) countTail atTop
  decay : Tendsto (fun A => (t A).α) countTail (𝓝 0)

variable {t : Counts → Demand}

theorem largeDecay {f : Counts → ℕ} (h : Tendsto f countTail atTop) :
    Tendsto (fun A => (largeTest (f A)).α) countTail (𝓝 0) := by
  have hr := (tendsto_natCast_atTop_atTop (R := ℝ)).comp h
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_mono (fun _ => le_max_right _ _) hr

theorem fullGraphs : ExhaustsGraphs fullDemand :=
  ⟨fullExhausts,countIndexLimit,largeDecay countIndexLimit⟩

theorem ExhaustsGraphs.coversTest (h : ExhaustsGraphs t) (v : WordTest) :
    ∀ᶠ A in countTail, CoversTest (t A).toWordTest v := by
  filter_upwards [h.length.eventually (eventually_ge_atTop v.k),
    h.power.eventually (eventually_ge_atTop v.m),
    h.decay.eventually (ge_mem_nhds v.pos),
    h.radius.eventually (eventually_ge_atTop v.R)] with A hk hm ha hr
  exact ⟨hk,hm,ha,hr⟩

theorem siteCountsLimit (j : ℕ) : Tendsto counts (siteTail j) countTail := by
  intro S hS
  obtain ⟨N,h⟩ := countEventually.mp (show ∀ᶠ A in countTail, A ∈ S from hS)
  exact siteEventually.mpr ⟨N,fun a hg hs _ => h (counts a) hg hs⟩

theorem inSiteBox (j : ℕ) : ∀ᶠ a in siteTail j, InBox a j :=
  siteEventually.mpr ⟨0,fun _ _ _ h => h⟩

theorem ExhaustsGraphs.onSites (h : ExhaustsGraphs t) (j : ℕ) (v : WordTest)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in siteTail j, InBox a ((counts a).index+1) ∧ CoversTest (t (counts a)).toWordTest v ∧
      2*(t (counts a)).ε < ε := by
  have he' := h.tolerance.const_mul 2
  rw [mul_zero] at he'
  have hc := siteCountsLimit j
  filter_upwards [inSiteBox j,hc.eventually (countIndexLimit.eventually (eventually_ge_atTop j)),
    hc.eventually (h.coversTest v),hc.eventually (he'.eventually (gt_mem_nhds he))]
    with a ha hj hv ht
  exact ⟨ha.mono (hj.trans (Nat.le_succ _)),hv,ht⟩

end QG.Cutoffs
