import QG.Scalar.Fields.Reconstruction.ReadingQuadrature

/-! The final mollification limit in the actual spacetime reading jet. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel

/-- The exact metric two-jet and scalar one-jet at a moving spacetime centre. -/
def exactReadingJet {P : Type*} (centre : P → Four) (g : P → Metric4)
    (f : P → Function4) (p : P) : ReadingJet :=
  (metricJetAt (g p) (centre p), f p (centre p), fun i => d4 (f p) i (centre p))

/-- The mollified evaluation along genuine spacetime fields. The time and
space components of the matter field are sampled as first derivatives. -/
def spacetimeMollifiedReadingJet {P : Type*} (ρ : ℝ) (φ : Function4) (centre : P → Four)
    (g : P → Metric4) (f : P → Function4) : P → ReadingJet :=
  mollifiedReadingJet ρ φ (fun q => g q.1 (centre q.1 + q.2))
    (fun q => f q.1 (centre q.1 + q.2)) (fun q i => d4 (f q.1) i (centre q.1 + q.2))

/-- The final limit is uniform on a compact family with jointly continuous
metric two-jets and scalar one-jets on a fixed positive buffer. -/
theorem spacetimeMollifiedReadingJet_uniform {P : Type*} [PseudoMetricSpace P]
    {K : Set P} (hK : IsCompact K) {R : ℝ} (hR : 0 < R)
    (centre : P → Four) (g : P → Metric4) (f : P → Function4)
    (hg : ∀ p ∈ K, ∀ i j, ContDiffOn ℝ 2 (fun q => g p q i j) (Metric.ball (centre p) R))
    (hgjet : ∀ i j (ls : List Index), ls.length ≤ 2 → ContinuousOn
      (fun q : P × Four => jet4 (fun z => g q.1 z i j) ls (centre q.1 + q.2))
      (K ×ˢ Metric.closedBall (0 : Four) R))
    (hfjet : ∀ (ls : List Index), ls.length ≤ 1 → ContinuousOn
      (fun q : P × Four => jet4 (f q.1) ls (centre q.1 + q.2))
      (K ×ˢ Metric.closedBall (0 : Four) R))
    (φ : ℝ → Function4) (hφ : ∀ ρ > 0, Mollifier ρ (φ ρ)) :
    ContinuousOn (exactReadingJet centre g f) K ∧
    TendstoUniformlyOn (fun ρ => spacetimeMollifiedReadingJet ρ (φ ρ) centre g f)
      (exactReadingJet centre g f) (𝓝[>] 0) K := by
  have hg0 (i j : Index) (ls : List Index) (hls : ls.length ≤ 2) :
      ContinuousOn (fun p => jet4 (fun z => g p z i j) ls (centre p)) K := by
    simpa only [Function.comp_def, id_eq, add_zero] using
      (hgjet i j ls hls).comp (continuous_id.prodMk continuous_const).continuousOn fun p hp =>
        ⟨hp, Metric.mem_closedBall_self hR.le⟩
  have hf0 (ls : List Index) (hls : ls.length ≤ 1) :
      ContinuousOn (fun p => jet4 (f p) ls (centre p)) K := by
    simpa only [Function.comp_def, id_eq, add_zero] using
      (hfjet ls hls).comp (continuous_id.prodMk continuous_const).continuousOn fun p hp =>
        ⟨hp, Metric.mem_closedBall_self hR.le⟩
  have hmatrix (ls : List Index) (hls : ls.length ≤ 2) :
      ContinuousOn (fun p => Matrix.of fun i j => jet4 (fun z => g p z i j) ls (centre p)) K :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hg0 i j ls hls
  have hgLim (i j : Index) (ls : List Index) (hls : ls.length ≤ 2) :
      TendstoUniformlyOn (fun ρ p => ∫ z in Metric.closedBall (0 : Four) ρ,
        jet4 (φ ρ) ls (-z) * g p (centre p + z) i j)
        (fun p => jet4 (fun z => g p z i j) ls (centre p)) (𝓝[>] 0) K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, mollifier_spacetime_jet_uniform_on hK hR centre
      (fun p z => g p z i j) (fun p hp => hg p hp i j) ls hls (hgjet i j ls hls) hε] with ρ hρ h
    intro p hp
    have he (z : Four) : centre p - (centre p + z) = -z := by abel
    rw [dist_comm, dist_eq_norm]
    simpa only [he] using h (φ ρ) (hφ ρ hρ) p hp
  have hfLim (ls : List Index) (hls : ls.length ≤ 1) :
      TendstoUniformlyOn (fun ρ p => ∫ z in Metric.closedBall (0 : Four) ρ,
        φ ρ (-z) * jet4 (f p) ls (centre p + z))
        (fun p => jet4 (f p) ls (centre p)) (𝓝[>] 0) K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, mollifier_uniform_on hK hR _ (hfjet ls hls) hε] with ρ hρ h
    intro p hp
    rw [dist_comm, dist_eq_norm]
    simpa only [add_zero] using h (φ ρ) (hφ ρ hρ) p hp
  refine ⟨?_, readingJet_uniformOn_of_components (fun i j => hgLim i j [] (by simp))
    (fun k i j => hgLim i j [k] (by simp)) (fun k l i j => hgLim i j [k,l] (by simp))
    (hfLim [] (by simp)) (fun i => hfLim [i] (by simp))⟩
  exact ((hmatrix [] (by simp)).prodMk ((continuousOn_pi.mpr fun k => hmatrix [k] (by simp)).prodMk
    (continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun l => hmatrix [k,l] (by simp)))).prodMk
    ((hf0 [] (by simp)).prodMk (continuousOn_pi.mpr fun i => hf0 [i] (by simp)))

end QG.Scalar.Fields
