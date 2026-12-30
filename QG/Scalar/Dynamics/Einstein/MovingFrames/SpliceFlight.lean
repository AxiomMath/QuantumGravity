import QG.Scalar.Dynamics.Einstein.MovingFrames.BroadFlight

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge)

set_option autoImplicit false

/-- The two flight bounds give a common bound for a strength sequence
that agrees at each index with one of the two original sequences. -/
theorem ResponseFlight.splice {c : Constants} {x : Realized c} {w : Field x}
    {L b u v : ℕ → ℝ} {d : History} {Y : ℕ → History → ℝ → Amp}
    (hL : Tendsto L atTop atTop)
    (h : ResponseFlight w L u d (fun n k => Y n k (u n)))
    (h' : ResponseFlight w L v d (fun n k => Y n k (v n)))
    (hb : ∀ n, b n = u n ∨ b n = v n) :
    ResponseFlight w L b d (fun n k => Y n k (b n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    rcases hb n with hn | hn
    · simpa only [hn] using h.1 n
    · simpa only [hn] using h'.1 n
  · intro i hi
    filter_upwards [h.2.1 i hi, h'.2.1 i hi] with n hu hv
    rcases hb n with hn | hn
    · simpa only [hn] using hu
    · simpa only [hn] using hv
  · intro i hi z hz m p hp
    obtain ⟨C, hC, hU⟩ := h.2.2 i hi z hz m p hp
    obtain ⟨D, _, hV⟩ := h'.2.2 i hi z hz m p hp
    refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
    filter_upwards [hU, hV, hL.eventually_ge_atTop 0] with n hu hv hLn
    have hPower : 0 ≤ L n ^ p := Real.rpow_nonneg hLn _
    rcases hb n with hn | hn
    · rw [hn]
      exact bound_enlarge hu (mul_le_mul_of_nonneg_right (le_max_left _ _) hPower)
    · rw [hn]
      exact bound_enlarge hv (mul_le_mul_of_nonneg_right (le_max_right _ _) hPower)

end QG.Scalar.Fields
