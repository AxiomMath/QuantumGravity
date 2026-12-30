import QG.Scalar.BlackHoles.Records.Memory.ArrivalCappedComparison
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedNorms

/-! Pull the release target back through the original measured coefficient
map and test it on the physical arrival carrier. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch Canonical.ReleasedColumn

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private abbrev Modes := ↥(joinOnlyPart Q)

set_option maxHeartbeats 1400000 in
/-- The positive placed release target gives a physical comparison with
the same lifted-test matrix coefficients under the coefficient isometry.
Each capped test enters at its physical carrier through the stopped coordinates.
The two norms are the measured L² error and the working-cut error. -/
theorem receiptCappedArrival_of_releaseCoefficients (V : Run Q r)
    (U : Unitary (Register (Modes (Q := Q))) (Register (Modes (Q := Q))))
    (I : Canonical.BH.Inputs B) (v : Letters.E)
    (target : Lp x.H.E 2 ((I.released.placement R).labelMeasure.prod volume : Measure JointIndex)) :
    let P := I.released.placement R
    let read := QG.Scalar.Binding.coefficientIso P.output
    let stopped := f.stopped.symm (arrival A i R h v)
    ∃ comparison : x.H.E,
      ‖arrival A i R h v - comparison‖ ≤
        ‖read (P.working stopped) - target‖ + ‖stopped - P.working stopped‖ ∧
      ∀ a : JoinOldRemovalIndex V, ∀ j : Modes (Q := Q),
        ⟪receiptCappedRemovedModeTest V U a j, comparison⟫_ℂ =
          ⟪read (f.stopped.symm (receiptCappedRemovedModeTest V U a j)), target⟫_ℂ := by
  intro P read stopped
  let C := read.toContinuousLinearMap
  refine ⟨f.stopped (C.adjoint target), ?_, ?_⟩
  · have hself : C.adjoint (read stopped) = stopped :=
      DFunLike.congr_fun read.adjoint_comp_self stopped
    have herr : ‖stopped - C.adjoint target‖ ≤ ‖read stopped - target‖ := by
      conv_lhs => rw [← hself, ← map_sub]
      exact (C.adjoint.le_opNorm _).trans (by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_of_le_one_left (norm_nonneg _) read.norm_toContinuousLinearMap_le)
    have hwork : read stopped - target =
        (read (P.working stopped) - target) + read (stopped - P.working stopped) := by
      rw [map_sub]
      abel
    calc
      _ = ‖stopped - C.adjoint target‖ := by
        conv_rhs => rw [← f.stopped.norm_map, map_sub]
        simp only [stopped, LinearIsometryEquiv.apply_symm_apply]
      _ ≤ ‖read stopped - target‖ := herr
      _ ≤ _ := by
        rw [hwork]
        simpa only [read.norm_map] using
          norm_add_le (read (P.working stopped) - target) (read (stopped - P.working stopped))
  · intro a j
    let test := receiptCappedRemovedModeTest V U a j
    change ⟪test, f.stopped (C.adjoint target)⟫_ℂ = ⟪read (f.stopped.symm test), target⟫_ℂ
    calc
      _ = ⟪f.stopped (f.stopped.symm test), f.stopped (C.adjoint target)⟫_ℂ := by
        rw [f.stopped.apply_symm_apply]
      _ = ⟪f.stopped.symm test, C.adjoint target⟫_ℂ := f.stopped.inner_map_map _ _
      _ = _ := ContinuousLinearMap.adjoint_inner_right C _ _

set_option maxHeartbeats 1300000 in
/-- Pull the measured coefficient test through the literal release Fourier
map. The resulting coefficient is the integral of the Fourier-adjoint
test against the original release fibres, on either witness branch. -/
theorem wholeRelease_test_integral (I : Canonical.BH.Inputs B) (hR : 0 < R)
    (t : ℝ) (positive : Bool)
    (test : Lp x.H.E 2 ((I.released.placement R).labelMeasure.prod volume : Measure JointIndex))
    (pre : Lp x.H.E 2 ((I.released.placement R).labelMeasure.prod volume : Measure ReleaseIndex)) :
    let μ := ((I.released.placement R).labelMeasure.prod volume : Measure ReleaseIndex)
    let F := (I.released.fourier R positive).toContinuousLinearMap
    ⟪test, I.released.whole R hR t positive pre⟫_ℂ =
      ∫ z, ⟪F.adjoint test z, (I.released.releasedField R hR t positive).fibre z (pre z)⟫_ℂ ∂μ := by
  intro μ F
  let W := I.released.releasedField R hR t positive
  change ⟪test, F (W.lift μ pre)⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [W.coe_lift pre] with z hz
  rw [hz]

end QG.Scalar.Records
