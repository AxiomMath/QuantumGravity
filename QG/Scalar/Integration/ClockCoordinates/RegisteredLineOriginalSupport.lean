import QG.Scalar.Integration.ClockLines.RegisteredLineAdditionalAction
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreShell
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreTranslation
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineOriginalCuts

/-! Read spatial momentum on the original band. Translation of the
centre gives reduction by every momentum event and leaves an entire
infinite-dimensional annulus for the additional multiplicity. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Witness
open QG.Scalar.Microscopic.ReleasedClockResolution (productCentreMomentum)
open Canonical.SpatialInput (translate)
open private linePartial_initial from QG.Scalar.Integration.ClockLines.RegisteredLineAdditionalAction

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {c : Constants} {μ : Measure Front.Fine} [IsFiniteMeasure μ]
    (R : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 (μ.prod (volume : Measure Space3)))

local notation "X" => (elementaryInputs c).witness
local notation "ν" => μ.prod (volume : Measure Space3)

variable (shift : ∀ (Y : Space3) (v : completedHilbert.E),
    ∀ᵐ q : Front.Fine × Space3 ∂μ.prod (volume : Measure Space3),
      R (translate (elementaryInputs c).witness Y v) q = R v (q.1, q.2 - Y))

include shift in
theorem lineOriginal_momentum (U : Set Space3) (hU : MeasurableSet U) (v : completedHilbert.E) :
    ∀ᵐ q ∂ν, productCentreMomentum (R (QG.Scalar.Binding.RowMomentum.cut X U v)) q =
      if q.2 ∈ U then productCentreMomentum (R v) q else 0 := by
  let F := (productCentreUnitary μ).toLinearIsometry.toContinuousLinearMap.comp R
  exact lineOriginal_cut X F (fun Y u => productCentreMomentum_translation μ Y (shift Y u)) U hU v

variable {P : Op completedHilbert} (hP : IsStarProjection P) (hR : ∀ v, ‖R v‖ = ‖P v‖)

include shift hP hR in
/-- Both appearances of the momentum cut act by the same real
indicator after transforming the original read. -/
theorem lineOriginal_reduce (U : Set Space3) (hU : MeasurableSet U) :
    Commute (QG.Scalar.Binding.RowMomentum.cut X U) P := by
  let Q : Op completedHilbert := QG.Scalar.Binding.RowMomentum.cut X U
  have hQ : IsStarProjection Q := QG.Scalar.Binding.RowMomentum.cut_projection X hU
  have h (u v : completedHilbert.E) :
      ⟪u, P v⟫_ℂ = ⟪productCentreMomentum (R u), productCentreMomentum (R v)⟫_ℂ := by
    rw [← productCentreUnitary_apply, ← productCentreUnitary_apply,
      (productCentreUnitary μ).inner_map_map, ← R.adjoint_inner_right,
      ← ContinuousLinearMap.comp_apply, linePartial_initial R hP hR]
  change Q * P = P * Q
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u, Q (P v)⟫_ℂ = ⟪u, P (Q v)⟫_ℂ
  rw [← Q.adjoint_inner_left, hQ.isSelfAdjoint.adjoint_eq, h, h, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lineOriginal_momentum R shift U hU u, lineOriginal_momentum R shift U hU v]
    with q hu hv
  refine (congrArg (fun z => ⟪z, productCentreMomentum (R v) q⟫_ℂ) hu).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => ⟪productCentreMomentum (R u) q, z⟫_ℂ) hv.symm)
  split
  · rfl
  · rw [inner_zero_left, inner_zero_right]

include shift hP hR in
/-- The dyadic original image lies in the inner half of the spatial
momentum ball. The unused annulus lies inside the required full range. -/
theorem lineOriginal_spatial (j : ℕ) (hμ : 0 < μ {q | q.1.1 = j})
    (dyad : ∀ v, ∀ᵐ q ∂ν, R v q ≠ 0 → q.1.1.1 = j)
    (fixed : ∀ v, QG.Scalar.Binding.RowMomentum.cut X (Metric.closedBall 0 (r j / 100)) (P v) = P v) :
    R.range ≤ spatialSpace μ j ∧ ¬ FiniteDimensional ℂ ↥(spatialSpace μ j ⊓ R.rangeᗮ) := by
  let U := Metric.closedBall (0 : Space3) (r j / 100)
  let Q : Op completedHilbert := QG.Scalar.Binding.RowMomentum.cut X U
  have hcomm := lineOriginal_reduce R shift hP hR U measurableSet_closedBall
  have hcut (v : completedHilbert.E) : R (Q v) = R v := by
    have h : P (Q v) = P v := (DFunLike.congr_fun hcomm.symm.eq v).trans (fixed v)
    apply sub_eq_zero.mp
    rw [← map_sub, ← norm_eq_zero, hR, map_sub, h, sub_self, norm_zero]
  have radius (v : completedHilbert.E) :
      ∀ᵐ q ∂ν, productCentreMomentum (R v) q ≠ 0 → ‖q.2‖ ≤ r j / 100 := by
    have h := lineOriginal_momentum R shift U measurableSet_closedBall v
    rw [show R (QG.Scalar.Binding.RowMomentum.cut X U v) = R v from hcut v] at h
    filter_upwards [h] with q hq hn
    have hm : q.2 ∈ U := by
      by_contra hh
      exact hn (hq.trans (ite_eq_right hh))
    simpa only [U, Metric.mem_closedBall, dist_zero_right] using hm
  refine ⟨?_, spatialSpace_inf_complement μ j hμ R radius⟩
  rintro _ ⟨v, rfl⟩
  apply (mem_spatialSpace μ j _).mpr
  filter_upwards [productCentreMomentum_dyad_support μ j (dyad v), radius v] with q hq hr hn
  have h : 0 < r j := by unfold r; positivity
  exact ⟨hq hn, (hr hn).trans (by linarith)⟩

end QG.Scalar.Integration.RegisteredClockBlocks
