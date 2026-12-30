import QG.Scalar.Geometry.Spacetime.ComparisonWaitBoundaryPatches
import QG.Scalar.Geometry.Spacetime.HarmonicWaitUniqueness
import QG.Scalar.Geometry.Flow.EinsteinTensorEvolution

/-! The same capped background carries the solved evolution, the original
history tangent, and finite dependence for both signed comparison waits. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical QG.Canonical.CommonDevelopment

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

/-- One canonical background and its two-sided history tangent satisfy
finite dependence, conditional on compatible local spacelike restarts. -/
theorem EinsteinFlow.canonical_background_with_finiteDependence_of_compatible_restart {c : Constants}
    (E : EinsteinFlow c) (hRestart : CompatibleRestartAtSection c)
    (x : Realized c) (hchart : x.Q.cutoff.chart = QG.Geometry.einsteinChart c) :
    ∃ e : Canonical.Background x, e.flow = E.flow ∧ e.lift = E.base.lift ∧
      (∃ S : History → ScalarModel.Tangent, Canonical.Linearizes e S ∧
        ∀ D, Canonical.GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h)) ∧
      FiniteDependence e := by
  obtain ⟨dI,hdI,_,hInitial⟩ := E.comparisonWait_harmonicInitialPatches
  obtain ⟨dO,hdO,_,hOverlap⟩ := E.comparisonWait_forwardConsistency
  obtain ⟨dB,hdB,_,hBoundary⟩ := E.comparisonWait_boundaryPatches_of_compatible_restart hRestart
  let d := min dI (min dO dB)
  obtain ⟨e,hf,hl,he,htime,hTang⟩ := E.canonical_background_below x hchart (lt_min hdI (lt_min hdO hdB))
  refine ⟨e,hf,hl,hTang,finiteDependence_of_localGeometry e ?_⟩
  intro y δ hy hySize hδ z ε hz hzSize hε t ht s hs _ _
  have hδd : δ ≤ d := hδ.2.trans he
  have hεd : ε ≤ d := hε.2.trans he
  refine ⟨fun O O' hO hO' σ hm => ?_,fun O O' hO hO' σ _ => ?_,fun O O' _ _ σ _ F hFull => ?_⟩
  · exact hInitial e hf hl htime hy hz hySize hzSize hδ hε
      (hδd.trans (min_le_left _ _)) (hεd.trans (min_le_left _ _)) ht hs hO hO' σ hm
  · exact hOverlap e hf hl htime hy hz hySize hzSize hδ hε
      (hδd.trans ((min_le_right _ _).trans (min_le_left _ _))) ht hs hO hO' σ
  · exact hBoundary e hf hl htime hy hz hySize hzSize hδ hε
      (hδd.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (hεd.trans ((min_le_right _ _).trans (min_le_right _ _))) ht hs F hFull

end QG.Scalar.Geometry
