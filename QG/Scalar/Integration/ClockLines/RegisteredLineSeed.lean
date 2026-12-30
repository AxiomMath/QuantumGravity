import QG.Scalar.BlackHoles.Binding.MovingFibres.HardCellWindow
import QG.Scalar.Laboratory.Resets.PathReset

/-! One normalized even window can be chosen before the clock and all its labels. The
smooth real profile of the laboratory reset has the required support. -/

noncomputable section

open MeasureTheory
open scoped ContDiff SchwartzMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.Null ScalarModel.BH
open QG.Scalar.Binding.PressureHardWindow (window)
open private resetPacket resetPacket_fresh from QG.Scalar.Laboratory.Resets.PathReset

set_option autoImplicit false

/-- All dyads use the same seed and the actual square-root length. -/
theorem exists_line_seed :
    ∃ g : 𝓢(ℝ, ℝ), Function.Even g ∧ tsupport g ⊆ Metric.ball 0 1 ∧
      (∫ v, g v ^ 2) = 1 ∧ ∀ j, packetWidth (window g (Real.sqrt (r j))) j := by
  obtain ⟨smooth, support, even, normalized⟩ := resetPacket_fresh
  have hs : tsupport resetPacket ⊆ Metric.ball 0 1 := by
    intro t ht
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, Set.mem_Ioo] using support ht
  have hc : HasCompactSupport resetPacket :=
    (isCompact_closedBall (0 : ℝ) 1).of_isClosed_subset isClosed_closure
      (hs.trans Metric.ball_subset_closedBall)
  let g := hc.toSchwartzMap (contDiff_infty.mpr smooth)
  exact ⟨g, even, hs, normalized, QG.Scalar.Binding.BareAddedTail.window_packetWidth g hs normalized⟩

end QG.Scalar.Integration.RegisteredClockBlocks
