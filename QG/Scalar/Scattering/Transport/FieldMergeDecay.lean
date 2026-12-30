import QG.Scalar.Scattering.Products.FieldOpeningNorm
import QG.Scalar.Scattering.DatedPackets.FieldOpeningTest
import QG.Scalar.Scattering.Transport.FieldCutPair

/-! Decay in operator norm on all remaining input legs, for the original
spatially covariant shear, after any of the three marks. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

variable {c : Constants} {x : Realized c} (p : Packets x) {S : Sectors x.H} {T : Op x.H}
  (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
  (hx : x.θ.boundary = (lateShear c).boundary S B)
  (j : MarkKind) {g : Amp} (hg : Amplitude g)

include p hT hx hg

theorem fieldOpening_flight (t : ℝ) :
    orderedOpening S T (markComplex j (orderedShift S) (freeFlight t g)) =
      orderedSplit S 1 1 (fieldFlight x t
        (orderedCount S 2 (T (markComplex j (orderedShift S) g)))) := by
  have hF : x.F = S.fock c.hbar := congrArg BoundaryData.fock hx
  have h : cutMark (lateShear c) S B j (freeFlight t g) =
      fieldFlight x t (cutMark (lateShear c) S B j g) :=
    cutMark_freeFlight p S B hx j t hg
  rw [cutMark_ordered p hT B hF j (freeFlight_valid t hg), cutMark_ordered p hT B hF j hg,
    map_add, map_smul, fieldFlight_single S hF p t hg] at h
  have he := smul_right_injective x.H.E Complex.I_ne_zero (add_left_cancel h)
  rw [← he, orderedSplit_count]
  rfl

theorem fieldMerge_decay (out : Bool) :
    Tendsto (fun t => (orderedOpening S T).adjoint ∘L
      orderedInsert (markComplex j (orderedShift S) (freeFlight t g))) (times out) (𝓝 0) := by
  have hF : x.F = S.fock c.hbar := congrArg BoundaryData.fock hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [fieldOpening_test S hF
    (orderedCount S 2 (T (markComplex j (orderedShift S) g))) out (ε/8) (by positivity)]
    with t ht
  rw [dist_zero_right]
  refine lt_of_le_of_lt (hT.merge_test_norm_unit _ (by positivity : 0 ≤ ε/8) ?_) (by linarith)
  intro u v hu hv
  rw [fieldOpening_flight p hT B hx j hg]
  exact ht u v hu hv

end QG.Scalar.Scattering
