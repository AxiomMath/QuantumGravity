import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleSteps
import QG.Scalar.Dynamics.Einstein.MovingFrames.BroadFlight

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)
open private waitTime_scaled from QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleSteps

set_option autoImplicit false

/-- At radius one, the forward transport of a scale path supplies the
ordinary graph bounds for each signed wait of the history. -/
theorem ScalePath.flight {c : Constants} {x : Realized c} {w : Field x}
    {W : ℝ → Unitary x.H x.H} {s : ResponseScale} {b : ℕ → ℝ}
    {Y : ℕ → History → ℝ → Amp} {d : History}
    (h : ScalePath w W s b Y d) (hR : ∀ n, s.R n = 1) :
    (∀ᶠ n in atTop, X 0 (Y n d (b n))) ∧
      ResponseFlight w s.L b d (fun n k => Y n k (b n)) := by
  refine ⟨h.last.mono (fun n hn => by simpa only [add_zero] using hn.self_of_nhds), ?_⟩
  refine ⟨fun n => h.start n (b n), ?_, ?_⟩
  · intro i hi
    exact (h.valid i hi).mono (fun n hn => by simpa only [add_zero] using hn.self_of_nhds)
  · intro i hi v hv
    have hInput : ScaleColumn x.F.energy s 1 v := by
      refine ⟨.of_forall fun _ => zero_le_one, fun m ε hε => ?_⟩
      choose C hC hAt using fun j => hv j ε hε
      let orders := Finset.range (m + 1)
      refine ⟨∑ j ∈ orders, C j, Finset.sum_nonneg (fun j _ => hC j), ?_⟩
      filter_upwards [(eventually_all_finset orders).mpr (fun j _ => hAt j),
        s.large.eventually_ge_atTop 0] with n hn hL j hj
      have hj' : j ∈ orders := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      have hPrice : C j ≤ ∑ k ∈ orders, C k :=
        Finset.single_le_sum (fun k _ => hC k) hj'
      simpa only [hR n, one_pow, Pi.one_apply, one_mul, mul_one] using
        bound_enlarge (hn j hj') (mul_le_mul_of_nonneg_right hPrice (Real.rpow_nonneg hL _))
    have hOutput := ((h.steps i hi).1.forward (ScalePair.same hInput)).actual
    intro m ε hε
    obtain ⟨C, hC, hAt⟩ := hOutput.2 m ε hε
    refine ⟨C, hC, hAt.mono fun n hn => ?_⟩
    simpa only [hR n, one_pow, Pi.one_apply, one_mul, mul_one, responseCutStep, cutWait,
      scaleCutStart, scaleCutEnd, add_zero, ← waitTime_scaled (b n) d hi] using hn m le_rfl

end QG.Scalar.Fields
