import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSequence
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTransfer
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadEntryFlight

/-! Direct moving-frame transfers for the quantum impulse and free flight. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein QG.Spectral
open Scattering.RadialRegistration (base)
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds
open private graphBound_free_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {L b : ℕ → ℝ} {x : ℕ → Amp}

private theorem trace_frame_valid (hx : BroadEntry c L b x) (n : ℕ) :
    Amplitude (broadFrameLabel c L x n) :=
  line_valid ((amplitude_congr (toAmp_toEnergy c (x n))).mpr (hx.input.valid n)) (L n)

/-- The unplaced Weyl impulse transfers directly between the two canonical frames. -/
theorem BroadEntry.trace_kick (hx : BroadEntry c L b x) (hs : SmallSignal L b)
    (z : Label) (hz : Annular (amplitude c.hbar z)) :
    BroadTransfer (base c) completedSectors L (broadFrameLabel c L x)
      (broadFrameLabel c L (broadKick (lateShear c) L b z x))
      (fun n => (lateShear c).W completedSectors whiteBasis
        (dilate (L n) ((L n*b n) • amplitude c.hbar z))) := by
  let e (n : ℕ) := dilate (L n) ((L n*b n) • amplitude c.hbar z)
  let q (n : ℕ) := idealImpulseExit (lateShear c) (L n) (broadFrameLabel c L x n) (e n)
  let U (n : ℕ) := (lateShear c).W completedSectors whiteBasis (e n)
  have hExact : BroadTransfer (base c) completedSectors L (broadFrameLabel c L x) q U :=
    ⟨_, (broadImpulse_transfer (x := base c) (lateShear c) completedSectors whiteBasis rfl
      hz hs (Eventually.of_forall (trace_frame_valid hx)) (Eventually.of_forall fun _ => rfl)).2⟩
  obtain ⟨V, hV⟩ := hExact
  refine ⟨V, hV.congr ?_ (Eventually.of_forall fun _ _ => rfl)⟩
  filter_upwards [hx.kick_eq (lateShear c) z hs.1, hs.1.eventually_gt_atTop 0]
    with n he hl
  have hq : Amplitude (q n) := idealImpulseExit_valid (lateShear c) hl (trace_frame_valid hx n)
    (dilate_valid hl (line_valid hz.1 _))
  have hp := (amplitude_congr he).mpr hq
  have hFrame : pulseLabFrame (base c) completedSectors (L n) (q n) =
      pulseLabFrame (base c) completedSectors (L n)
        (broadFrameLabel c L (broadKick (lateShear c) L b z x) n) :=
    congrArg (fun D : Unitary completedHilbert completedHilbert => D.trans ((base c).F.scaling (L n)))
      (completedSectors.displacement_congr hq hp he.symm)
  intro v
  rw [hFrame]
  rfl

/-- The unplaced free flight is exactly free in the transported laboratory frame. -/
theorem BroadEntry.trace_flight (hx : BroadEntry c L b x) (hL : Tendsto L atTop atTop) (T : ℝ) :
    BroadTransfer (base c) completedSectors L (broadFrameLabel c L x)
      (broadFrameLabel c L (fun n => freeFlight T (x n)))
      (fun n => lowerClock_freeUnitary (base c) (L n*T)) := by
  let U (n : ℕ) := lowerClock_freeUnitary (base c) (L n*T)
  let V (_ : ℕ) := lowerClock_freeUnitary (base c) T
  let A (n : ℕ) := pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n)
  let B (n : ℕ) := pulseLabFrame (base c) completedSectors (L n)
    (broadFrameLabel c L (fun n => freeFlight T (x n)) n)
  have hExact (n : ℕ) (hl : 0 < L n) (v : (base c).H.E) :
      ((A n).trans (U n)).trans (B n).symm v = V n v := by
    apply (B n).injective
    change (B n) ((B n).symm (U n (A n v))) = (B n) (V n v)
    rw [(B n).apply_symm_apply]
    dsimp only [A, B]
    rw [broad_frame_flight c L x T n]
    change (completedSectors.fock c.hbar).free (L n*T)
        (completedSectors.scaling (L n) (completedSectors.displacement (broadFrameLabel c L x n) v)) =
      completedSectors.scaling (L n)
        (completedSectors.displacement (freeFlight T (broadFrameLabel c L x n))
          ((completedSectors.fock c.hbar).free T v))
    rw [completedSectors.free_scaling c.quantum hl]
    exact congrArg (fun w : completedHilbert.E => completedSectors.scaling (L n) w)
      (completedSectors.free_displacement c.quantum T (trace_frame_valid hx n) v)
  refine ⟨V, BroadSteps.comparison ?_⟩
  intro φ hφ R D v hv
  have hScale := hL.comp hφ
  constructor
  · intro m _ ξ hξ
    have hGrow := ((tendsto_rpow_atTop hξ).comp hScale).eventually_ge_atTop (2 : ℝ)
    filter_upwards [hv.2 m, hv.1, hGrow] with n hGraph hIn hGrow
    change (base c).F.energy.graphBound m ((base c).F.free T (v n)) _
    exact graphBound_mono_carry _ (graphBound_free_rare (x := base c) T hGraph)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hGrow ((norm_nonneg _).trans hIn.2.2))
        (pow_nonneg (zero_le_one.trans hIn.1) _))
  · intro ξ _
    filter_upwards [hScale.eventually_gt_atTop 0, hv.1] with n hn hIn
    change ‖((A (φ n)).trans (U (φ n))).trans (B (φ n)).symm (v n) - V (φ n) (v n)‖ ≤ _
    rw [hExact (φ n) hn (v n), sub_self, norm_zero]
    positivity [(norm_nonneg _).trans hIn.2.2, zero_le_one.trans hIn.1]

end QG.Scalar.Dynamics.Radiation
