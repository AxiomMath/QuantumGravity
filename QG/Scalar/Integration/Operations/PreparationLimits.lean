import QG.Scalar.Integration.Operations.DisabledLimits
import QG.Scalar.Integration.Operations.PromisedStock
import QG.Scalar.Integration.Operations.WholeRecords
import QG.Witness.PortReadout

/-! Strong convergence of the entrance isometries controls the complete
whole record when the subsequent instrument is common. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Integration

open QG.ScalarModel QG.Witness QG.Cutoffs
open QG.Canonical QG.Canonical.OperatedLimits

variable {c : Constants} {x : Realized c} {r : Request x.H} {K : Hilbert}

/-- The actual whole instrument is an isometric preparation followed by
the supplied instrument at the original history. This equation includes
every measurable event of the actual outcome type. -/
def PreparedAt (P : Run x r) (I : Instrument K r.port OperatedLimits.History r.outcome)
    (J : Iso x.H K) : Prop :=
  ∀ D, MeasurableSet D → ∀ B,
    (P.event r.history D).pull B = isometry J ((I.event r.history D).pull B)

/-- The comparison is uniform over all countable idle systems, all joint
states with the promised marginal and all finite disjoint record tests. -/
theorem completeAt_of_preparations {P : Run x r} {I : Instrument K r.port OperatedLimits.History r.outcome}
    {J₁ J₂ : Iso x.H K} (hP : PreparedAt P I J₁) (h₀ : PreparedAt r.proposed I J₂)
    {ε : ℝ} (hε : promisedStockError r.stock J₁ J₂ < ε) : CompleteAt P ε := by
  apply completeAt_of_advanced hε
  intro R _ ρ hρ A hA hB
  rw [firstAfterIso J₁ (P := I) r.history hP, firstAfterIso J₂ (P := I) r.history h₀]
  exact promisedStock_readingBound I r.history J₁ J₂ hρ A hA hB

/-- Strong convergence at each fixed vector on both native count tails
gives the complete comparison on the actual runs at the request history. -/
theorem wholeLimit_of_preparations {whole : Native.Family x r}
    {I : Instrument K r.port OperatedLimits.History r.outcome} {J : Native.Index x → Iso x.H K}
    {J₀ : Iso x.H K} (hP : ∀ i, PreparedAt (whole i) I (J i))
    (h₀ : PreparedAt r.proposed I J₀)
    (hJ : ∀ (v : x.H.E) (ε : ℝ), 0 < ε → Native.EventuallyBoth fun i =>
      dist (J i v) (J₀ v) < ε) :
    WholeLimit whole := by
  intro ε hε bg bs
  let G := levelGrid bg bs x.Q.cutoff.series.threshold
  have hStrong (v : x.H.E) : Tendsto (fun i : G.Index => J ⟨bg, bs, i⟩ v)
      G.tail (𝓝 (J₀ v)) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => G.rectangle.mpr ?_
    obtain ⟨Ng, Ns, hN⟩ := hJ v δ hδ bg bs
    exact ⟨max Ng Ns, fun i hg hs =>
      hN i ((le_max_left _ _).trans hg) ((le_max_right _ _).trans hs)⟩
  obtain ⟨N, hN⟩ := G.rectangle.mp
    ((promisedStockError_tendsto r.stock hStrong).eventually (gt_mem_nhds hε))
  exact ⟨N, N, fun i hg hs => completeAt_of_preparations (hP ⟨bg, bs, i⟩) h₀ (hN i hg hs)⟩

/-- On the promised input, the actual disabled apparatus waits converge
uniformly on compact dates in the predual norm, with every countable idle. -/
theorem disabledPreparations_uniform (h : FullFit x.Q.cutoff x.C x.Q.embed)
    (P : Apparatus x) (J : Iso x.H P.H) (start stop : ℝ) {T : Set ℝ} (hT : IsCompact T)
    (τ : State x.H) {ε : ℝ} (hε : 0 < ε) :
    Native.EventuallyBoth (x := x) fun i =>
      ∀ t ∈ T, ∀ (R : Type) [Countable R] (ρ : Density (Idle x.H R)), HasMarginal ρ τ →
        predual
          (Recognition.includeDensity (((nativeDisabled P i start stop).U t).toLinearIsometry.comp J) ρ)
          (Recognition.includeDensity ((P.free (t - start)).toLinearIsometry.comp J) ρ) < ε := by
  intro bg bs
  let G := levelGrid bg bs x.Q.cutoff.series.threshold
  let J₁ (i : G.Index) (t : ℝ) :=
    ((nativeDisabled P ⟨bg, bs, i⟩ start stop).U t).toLinearIsometry.comp J
  let J₂ (t : ℝ) := (P.free (t - start)).toLinearIsometry.comp J
  have hwait (v : x.H.E) :
      TendstoUniformlyOn (fun i t => J₁ i t v) (fun t => J₂ t v) G.tail T :=
    nativeDisabled_uniform h P bg bs start stop hT (J v)
  obtain ⟨N, hN⟩ := G.rectangle.mp
    (Metric.tendstoUniformlyOn_iff.mp (promisedStockError_uniform τ hwait) ε hε)
  refine ⟨N, N, fun i hg hs t ht R _ ρ hρ => ?_⟩
  apply (includeDensity_predual_le_promisedStock (J₁ i t) (J₂ t) hρ).trans_lt
  have herr := hN i hg hs t ht
  rw [dist_zero_left, Real.norm_eq_abs] at herr
  exact (le_abs_self _).trans_lt herr

/-- A supplied entrance followed by the actual disabled apparatus wait
and a common whole instrument satisfies the native whole comparison. -/
theorem wholeLimit_of_disabled_preparations (h : FullFit x.Q.cutoff x.C x.Q.embed)
    (P : Apparatus x) (J : Iso x.H P.H) (start stop t : ℝ)
    {whole : Native.Family x r} {I : Instrument P.H r.port OperatedLimits.History r.outcome}
    (hP : ∀ i, PreparedAt (whole i) I
      (((nativeDisabled P i start stop).U t).toLinearIsometry.comp J))
    (h₀ : PreparedAt r.proposed I ((P.free (t - start)).toLinearIsometry.comp J)) :
    WholeLimit whole := by
  apply wholeLimit_of_preparations hP h₀
  intro v ε hε bg bs
  obtain ⟨Ng, Ns, hN⟩ := nativeDisabled_eventuallyBoth h P start stop
    (T := {t}) isCompact_singleton (J v) hε bg bs
  exact ⟨Ng, Ns, fun i hg hs => (dist_comm _ _).trans_lt (hN i hg hs t (Set.mem_singleton t))⟩

end QG.Scalar.Integration
