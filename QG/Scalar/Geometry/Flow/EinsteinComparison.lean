import QG.Scalar.Geometry.Spacetime.ComparisonWaitUniqueness
import QG.Scalar.Geometry.Flow.EinsteinTensorEvolution

/-! The selected canonical background has unique ordered overlaps on all
of its comparison waits. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry.EinsteinFlow
open QG.ScalarModel QG.Canonical QG.Canonical.CommonDevelopment

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

/-- The same background and tangent admit at most one marked identification
on every common overlap of two of their comparison waits. -/
theorem canonical_background_with_overlap {c : Constants} (F : EinsteinFlow c)
    (x : Realized c) (hchart : x.Q.cutoff.chart = QG.Geometry.einsteinChart c) :
    ∃ e : Canonical.Background x, e.flow = F.flow ∧ e.lift = F.base.lift ∧
      (∃ S : History → ScalarModel.Tangent, Canonical.Linearizes e S ∧
        ∀ D, Canonical.GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h)) ∧
      ∀ y δ, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 e.small →
        ∀ z ε, SmoothEnergy z → xNorm 6 z ≤ ε → ε ∈ Ioc 0 e.small →
          ∀ t (ht : t ∈ comparisonTimes e δ) s (hs : s ∈ comparisonTimes e ε)
            O O', IsOpen O → IsOpen O' → ∀ σ : SliceIdentification O O',
            ForwardConsistency (comparisonWait e y δ t ht) (comparisonWait e z ε s hs) σ := by
  obtain ⟨d, hd, _, hu⟩ := F.comparisonWait_forwardConsistency
  obtain ⟨e, hf, hl, he, ht, hS⟩ := F.canonical_background_below x hchart hd
  refine ⟨e, hf, hl, hS, ?_⟩
  intro y δ hy hySize hδ z ε hz hzSize hε t ht' s hs O O' hO hO' σ
  exact hu e hf hl ht hy hz hySize hzSize hδ hε (hδ.2.trans he) ht' hs hO hO' σ

end QG.Scalar.Geometry.EinsteinFlow
