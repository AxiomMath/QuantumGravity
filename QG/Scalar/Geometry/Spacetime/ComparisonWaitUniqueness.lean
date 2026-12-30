import QG.Scalar.Geometry.Spacetime.VerticalSliceTrace
import QG.Scalar.Geometry.Flow.EinsteinVerticalTrace

/-! Forward consistency on the actual signed comparison waits. -/

noncomputable section
open Set Matrix

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical QG.Canonical.CommonDevelopment

private theorem comparisonWait_ADM {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {y : Amp} {δ t : ℝ} (hy : SmoothEnergy y)
    (hsize : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 e.small) (ht : t ∈ comparisonTimes e δ)
    {p : Four} (hp : p.1 ∈ comparisonTimes e δ) :
    ∃ (h : Mat3) (N : ℝ) (V : Space3), h.PosDef ∧ 0 < N ∧
      (comparisonWait e y δ t ht).metric p = assemble h N (fun j => V j) := by
  obtain ⟨hflow,_,_⟩ := e.evolution y δ hy hsize hδ
  obtain ⟨hb,hs,_⟩ := hflow.2 p.1 (Ioo_subset_Icc_self hp)
  obtain ⟨hh, hn, _, _⟩ := (e.constrained _ hb hs).1.margins p.2
  let a := e.lift (e.flow y p.1)
  exact ⟨spatialMetric c (e.flow y p.1) a p.2,
    1 + a.2.1 p.2, WithLp.toLp 2 (fun j : Axis => a.2.2 j p.2), hh, hn, rfl⟩

/-- Any canonical comparison waits with causal vertical lines on the source
strip have unique ordered comparison maps on their common overlap. -/
theorem comparisonWait_forwardConsistency {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x)
    {y z : Amp} {δ ε t s : ℝ} (hy : SmoothEnergy y) (hz : SmoothEnergy z)
    (hySize : xNorm 6 y ≤ δ) (hzSize : xNorm 6 z ≤ ε)
    (hδ : δ ∈ Ioc 0 e.small) (hε : ε ∈ Ioc 0 e.small)
    (ht : t ∈ comparisonTimes e δ) (hs : s ∈ comparisonTimes e ε)
    (hVert : ∀ p : Four, p.1 ∈ comparisonTimes e δ →
      metricPair ((comparisonWait e y δ t ht).metric p) (1,0) (1,0) ≤ 0)
    {O O' : Set Space3} (hO : IsOpen O) (hO' : IsOpen O') (σ : SliceIdentification O O') :
    ForwardConsistency (comparisonWait e y δ t ht) (comparisonWait e z ε s hs) σ := by
  refine forwardConsistency_of_slice_trace hO hO'
    (comparisonWait_solved e hy hySize hδ ht) (comparisonWait_solved e hz hzSize hε hs) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h, N, V, hh, _, hg⟩ := comparisonWait_ADM e hz hzSize hε hs hp
    rw [hg]
    exact (ADM.assemble_symm _ _ _ (Matrix.isHermitian_iff_isSymm.mp hh.1)).eq
  · intro r _
    obtain ⟨h, N, V, hh, hN, hg⟩ := comparisonWait_ADM e hy hySize hδ ht (p := (t,r)) ht
    obtain ⟨k, P, W, hk, hP, hg'⟩ := comparisonWait_ADM e hz hzSize hε hs
      (p := (s,σ.toFun r)) hs
    exact ⟨h, k, N, P, V, W, Matrix.isHermitian_iff_isSymm.mp hh.1, hk, hN, hP, hg, hg'⟩
  · intro F G p hp
    exact subdevelopment_vertical_trace F.source_domain G.source_domain ordConnected_Ioo hVert hp

/-- On a common smaller ball around the stationary vacuum, ordered overlaps
of the actual Einstein comparison waits satisfy forward consistency. -/
theorem EinsteinFlow.comparisonWait_forwardConsistency {c : Constants} (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧
      ∀ {x : Realized c} (e : QG.Canonical.Background x), e.flow = F.flow → e.lift = F.base.lift →
        e.time ≤ F.time → ∀ {y z : Amp} {δ ε t s : ℝ}, SmoothEnergy y → SmoothEnergy z →
          xNorm 6 y ≤ δ → xNorm 6 z ≤ ε → δ ∈ Ioc 0 e.small → ε ∈ Ioc 0 e.small → δ ≤ d →
          ∀ (ht : t ∈ comparisonTimes e δ) (hs : s ∈ comparisonTimes e ε)
            {O O' : Set Space3}, IsOpen O → IsOpen O' → ∀ σ : SliceIdentification O O',
            ForwardConsistency (comparisonWait e y δ t ht) (comparisonWait e z ε s hs) σ := by
  obtain ⟨d, hd, hdF, hVert⟩ := F.vertical_timelike
  refine ⟨d, hd, hdF, ?_⟩
  intro x e hf hl htime y z δ ε t s hy hz hySize hzSize hδ hε hdδ ht hs O O' hO hO' σ
  refine Geometry.comparisonWait_forwardConsistency e hy hz hySize hzSize hδ hε ht hs ?_ hO hO' σ
  intro p hp
  have hAbs : |p.1| < e.time / δ := abs_lt.mpr hp
  have hsmall : |p.1| < 4 * F.time / δ :=
    (hAbs.trans_le (div_le_div_of_nonneg_right htime hδ.1.le)).trans (F.public_time hδ.1)
  change metricPair (metricPath c e.lift (e.flow y) p) (1,0) (1,0) ≤ 0
  rw [hf, hl]
  exact (hVert hy hySize ⟨hδ.1,hdδ⟩ p hsmall).le

end QG.Scalar.Geometry
