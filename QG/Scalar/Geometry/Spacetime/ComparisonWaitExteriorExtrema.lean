import QG.Scalar.Geometry.Spacetime.ComparisonWaitCausalComposition
import QG.Scalar.Geometry.Spacetime.ComparisonWaitBoundaryLimit
import QG.Scalar.Geometry.Spacetime.PairedExteriorTransport

/-! Simultaneous paired exterior extrema in the actual small Einstein waits. -/

noncomputable section
open Set Matrix

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical QG.Canonical.CommonDevelopment QG.Scalar.Fields Gauge

/-- The ADM description of an actual comparison wait supplies the closed
future-cone transport law for any comparison inside that wait. -/
theorem comparisonWait_closed_future {c : Constants} {x : Realized c}
    (e : QG.Canonical.Background x) {y : Amp} {δ t : ℝ} (hy : SmoothEnergy y)
    (hSize : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 e.small) (ht : t ∈ comparisonTimes e δ)
    {B : Wait} (P : OpenComparison (comparisonWait e y δ t ht) B)
    (hTimes : ∀ p ∈ P.source, p.1 ∈ comparisonTimes e δ) :
    ∀ p ∈ P.source, ∀ w : Four, 0 ≤ w.1 →
      metricPair ((comparisonWait e y δ t ht).metric p) w w ≤ 0 → 0 ≤ (fderiv ℝ P.toFun p w).1 := by
  intro p hp w hw hc
  obtain ⟨h,N,V,hh,hN,hg⟩ := comparisonWait_boundary_ADM e hy hSize hδ ht p (hTimes p hp)
  exact P.closed_future_of_ADM hp (Matrix.isHermitian_iff_isSymm.mp hh.1) hN V hg w hw hc

/-- A single uniform smaller entrance size provides the complete marked
causal controls of each actual comparison wait. -/
theorem EinsteinFlow.comparisonWait_marked_causal_control {c : Constants} (E : EinsteinFlow c) :
    ∃ d > 0, d ≤ E.size ∧
      ∀ {x : Realized c} (e : QG.Canonical.Background x),
        e.flow = E.flow → e.lift = E.base.lift → e.time ≤ E.time →
        ∀ {y : Amp} {δ t : ℝ}, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 e.small →
          δ ≤ d → ∀ ht : t ∈ comparisonTimes e δ,
            Nonempty (MarkedCausalControl (c := c) (comparisonWait e y δ t ht)) := by
  obtain ⟨d,hd,hdE,h⟩ := E.comparisonWait_causal_control
  refine ⟨d,hd,hdE,?_⟩
  intro x e hf hl he y δ t hy hSize hδ hδd ht
  obtain ⟨hSpeed,hVert,hComp,hMixed⟩ := h e hf hl he hy hSize hδ hδd ht
  exact ⟨⟨comparisonWait_solved e hy hSize hδ ht,ordConnected_Ioo,9,1/4,
    by norm_num,by norm_num,by norm_num,hSpeed,hVert,hMixed,hComp⟩⟩

/-- With independent truncation radii and marked dates, a paired exterior
limit inside the actual two Einstein domains has simultaneous extrema. -/
theorem EinsteinFlow.comparisonWait_paired_exterior_extrema {c : Constants} (E : EinsteinFlow c) :
    ∃ d > 0, d ≤ E.size ∧
      ∀ {x : Realized c} (e : QG.Canonical.Background x),
        e.flow = E.flow → e.lift = E.base.lift → e.time ≤ E.time →
        ∀ {y z : Amp} {δ ε t s : ℝ}, SmoothEnergy y → SmoothEnergy z →
          xNorm 6 y ≤ δ → xNorm 6 z ≤ ε → δ ∈ Ioc 0 e.small → ε ∈ Ioc 0 e.small →
          δ ≤ d → ε ≤ d → ∀ (ht : t ∈ comparisonTimes e δ) (hs : s ∈ comparisonTimes e ε)
            {O O' : Set Space3} {σ : SliceIdentification O O'},
            let A := comparisonWait e y δ t ht
            let B := comparisonWait e z ε s hs
            ∀ (F : Identification A B σ) {p : Four × Four}, p ∈ pairedExterior F →
              p.1 ∈ A.domain O → p.2 ∈ B.domain O' →
              ∃ q ∈ pairedExterior F, q.1 ∈ A.domain O ∧ q.2 ∈ B.domain O' ∧
                (∀ r ∉ F.source, (r,q.1) ∈ closure (towardsMarkedSliceGraph A) → r = q.1) ∧
                (∀ r ∉ F.target, (r,q.2) ∈ closure (towardsMarkedSliceGraph B) → r = q.2) := by
  obtain ⟨d,hd,hdE,h⟩ := E.comparisonWait_marked_causal_control
  refine ⟨d,hd,hdE,?_⟩
  intro x e hf hl he y z δ ε t s hy hz hySize hzSize hδ hε hδd hεd ht hs O O' σ A B F p hp hu hv
  obtain ⟨hA⟩ := h e hf hl he hy hySize hδ hδd ht
  obtain ⟨hB⟩ := h e hf hl he hz hzSize hε hεd hs
  let P := OpenComparison.ofIdentification F
  exact Identification.exists_paired_exterior_extrema_of_control F hA hB
    (comparisonWait_closed_future e hy hySize hδ ht P
      (fun q hq => (interior_subset (F.source_domain.inside hq)).1))
    (comparisonWait_closed_future e hz hzSize hε hs P.symm
      (fun q hq => (interior_subset (F.target_domain.inside hq)).1)) hp hu hv

end QG.Scalar.Geometry
