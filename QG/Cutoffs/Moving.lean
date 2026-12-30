import QG.Recognition.Uniform

/-! Compact parameter families. A joint limit with one varying
parameter already supplies the continuity of the limiting family. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs

variable {ι Ω E : Type*} {l : Filter ι} [TopologicalSpace Ω] [PseudoMetricSpace E]
    {A : ι → Ω → E} {B : Ω → E}

def MovingLimit (l : Filter ι) (A : ι → Ω → E) (B : Ω → E) : Prop :=
  ∀ θ, Tendsto (fun z => A z.1 z.2) (l ×ˢ 𝓝 θ) (𝓝 (B θ))

theorem MovingLimit.point (h : MovingLimit l A B) (θ : Ω) :
    Tendsto (fun i => A i θ) l (𝓝 (B θ)) :=
  (h θ).comp (tendsto_id.prodMk tendsto_const_nhds)

theorem MovingLimit.continuous [l.NeBot] (h : MovingLimit l A B) : Continuous B := by
  refine continuous_iff_continuousAt.mpr fun θ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨_,hi,_,hs,ht⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (h θ) (ε/2) (by positivity))
  filter_upwards [hs] with φ hφ
  apply lt_of_le_of_lt _ (half_lt_self hε)
  exact le_of_tendsto ((h.point φ).dist tendsto_const_nhds)
    (hi.mono fun _ hz => (ht hz hφ).le)

theorem MovingLimit.uniform [l.NeBot] [CompactSpace Ω] (h : MovingLimit l A B) :
    TendstoUniformly A B l := by
  refine tendstoUniformlyOn_univ.mp (Recognition.compactUniform isCompact_univ
    h.continuous.continuousOn fun θ _ => ?_)
  rw [nhdsWithin_univ]
  exact h θ

theorem movingOfUniform (hu : TendstoUniformly A B l) (hc : Continuous B) :
    MovingLimit l A B := by
  intro θ
  have hb : Tendsto (fun z : ι × Ω => B z.2) (l ×ˢ 𝓝 θ) (𝓝 (B θ)) :=
    (hc.tendsto θ).comp tendsto_snd
  apply hb.congr_dist
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [tendsto_fst.eventually (Metric.tendstoUniformly_iff.mp hu ε hε)]
    with z hz
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hz z.2

end QG.Cutoffs
