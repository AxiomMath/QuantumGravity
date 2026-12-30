import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumScreen

/-! Use exactly the momentum cutoff of the Cartesian ordinary
slots on both signed carriers. -/

noncomputable section

open Filter Set Metric
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel
open private cutoff cutoff_smooth cutoff_one cutoff_neg cutoff_zero_large from
  QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSlotPowers
open private spectrumScreen_cutoff_low from
  QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumScreen

set_option autoImplicit false
set_option synthInstance.maxSize 4096

def flightFrameWindow (k : Space3) : ℂ := cutoff k

theorem flight_frame_window :
    ContDiff ℝ ∞ flightFrameWindow ∧ HasCompactSupport flightFrameWindow ∧
    (0:Space3) ∉ tsupport flightFrameWindow ∧
    (∀ k, flightFrameWindow (-k) = flightFrameWindow k) ∧
    (∀ k : Space3, ‖k‖ ∈ Icc (1/4:ℝ) 4 → flightFrameWindow k = 1) ∧
    ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ v : Space3, ‖v‖ ≤ 1/4 →
      flightFrameWindow (p+v) = 1 := by
  have hOne (k : Space3) (hk : ‖k‖ ∈ Icc (1/4:ℝ) 4) : flightFrameWindow k = 1 := by
    rw [flightFrameWindow,cutoff_one k hk,Complex.ofReal_one]
  refine ⟨Complex.ofRealCLM.contDiff.comp cutoff_smooth,?_,?_,
    fun k => congrArg Complex.ofReal (cutoff_neg k),hOne,?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Space3) 5) fun k hk => ?_
    have hlarge : 5 ≤ ‖k‖ :=
      le_of_lt (lt_of_not_ge (by simpa only [mem_closedBall,dist_zero_right] using hk))
    rw [flightFrameWindow,cutoff_zero_large k hlarge,Complex.ofReal_zero]
  · apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [ball_mem_nhds (0 : Space3) (by norm_num : (0:ℝ) < 1/16)] with k hk
    rw [mem_ball,dist_zero_right] at hk
    rw [flightFrameWindow,spectrumScreen_cutoff_low k hk.le,Complex.ofReal_zero]
    rfl
  intro p hp hp' v hv
  apply hOne
  have h₁ := norm_add_le p v
  have h₂ := norm_sub_le (p+v) v
  rw [add_sub_cancel_right] at h₂
  constructor <;> linarith only [h₁,h₂,hp,hp',hv]

end QG.Scalar.Fields
