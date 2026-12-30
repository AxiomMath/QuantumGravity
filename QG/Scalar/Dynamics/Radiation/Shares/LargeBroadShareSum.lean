import QG.Scalar.Dynamics.Radiation.Shares.BroadShareSum

/-! The coefficient estimate for a single wait composes with the
coefficient estimate for the remaining word. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Recognition hiding duration
open private flight_congr from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private freeFlight_add_amp from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra

set_option autoImplicit false

variable {c : Constants} {N : ℕ}

theorem BroadShareSum.nil (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (B : Shear c) (L k : ℕ → ℝ) (u : Amp) (v : ℕ → Amp) :
    BroadShareSum C w B L k [] u v u v := by
  unfold BroadShareSum
  apply (BroadCoefficientError.zero c).congr
  exact Eventually.of_forall fun _ => by
    simpa only [Pi.zero_apply, duration, List.map_nil, List.sum_nil, freeFlight_zero,
      closingListCoefficient, add_zero, sub_self] using
      (EventuallyEq.rfl : (0 : Amp) =ᵐ[volume] 0)

/-- Transport the head coefficient through the remaining waits and
cancel the primitive at the intermediate boundary. -/
theorem broad_share_cons {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {B : Shear c} {L k : ℕ → ℝ} {s : History} {u z : Amp} {v q v' : ℕ → Amp}
    {a : Label} {T : ℝ} (hL : Tendsto L atTop atTop) (hu : Annular (u + amplitude c.hbar a))
    (hWait : BroadCoefficientError c (fun n =>
      toEnergy c (q n - broadShareComplement C w (k n) (L n) T (u + amplitude c.hbar a))))
    (hTail : BroadShareSum C w B L k s (freeFlight T (u + amplitude c.hbar a))
      (fun n => freeFlight T
        (v n + broadSharePrimitive C w B (k n) (L n) (u + amplitude c.hbar a) -
          broadSharePrimitive C w B (k n) (L n) u) + q n) z v') :
    BroadShareSum C w B L k ((a,T)::s) u v z v' := by
  unfold BroadShareSum at hTail ⊢
  apply (hWait.flight_add (duration s) hTail).congr
  filter_upwards [hL.eventually (broad_share_flight C w B T hu)] with n hn
  have hTransport := flight_congr (duration s)
    (hn (k n) (v n) (broadSharePrimitive C w B (k n) (L n) u) (q n))
  simp only [freeFlight_add_amp (duration s), ← freeFlight_add_time] at hTransport
  have hDate : duration ((a,T)::s) = T + duration s := rfl
  filter_upwards [hTransport] with p hp
  simp only [Pi.add_apply] at hp
  simp only [hDate, closingListCoefficient, Pi.add_apply, Pi.sub_apply]
  rw [hp]
  abel

end QG.Scalar.Dynamics.Radiation
