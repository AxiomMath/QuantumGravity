import QG.Scalar.Fields.Reconstruction.StressAssembly
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadEntryFlight

/-! Signed wait dates at marked histories and the free flight of entry data. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open private prefixAt_eq from QG.Scalar.Geometry.Spacetime.Restart
open private toEnergy_flight from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
open private softBall_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
open private flight_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A fixed wait index stays bounded across all marks of a good family. -/
theorem orbit_wait_bounded {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {U : Set History} (hU : Canonical.GoodFamily e U) (i : ℕ) :
    ∃ B : ℝ, ∀ d ∈ U, ∀ h, Mark d h → |waitTime h i| ≤ B := by
  obtain ⟨B, hB, hBound⟩ := stress_waitTime_bounded e hU i
  refine ⟨B, ?_⟩
  intro d hd h hm
  rcases hm with rfl | ⟨j, hj, s, hs, rfl⟩
  · simpa [waitTime] using hB
  have hTake : (d.take j).length = j := List.length_take_of_le hj.le
  rw [prefixAt_eq d hj s]
  rcases lt_trichotomy i j with hBefore | hEqual | hAfter
  · simpa only [waitTime, List.getElem?_append_left (hTake.symm ▸ hBefore),
      List.getElem?_take_of_lt hBefore] using hBound d hd
  · subst i
    have hDate : waitTime (d.take j ++ [(d[j].1, s * d[j].2)]) j = s * waitTime d j := by
      simp only [waitTime, List.getElem?_append_right hTake.le, hTake, Nat.sub_self,
        List.getElem?_cons_zero, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hDate, abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hBound d hd)
  · have hLength : (d.take j ++ [(d[j].1, s * d[j].2)]).length ≤ i := by
      rw [List.length_append, hTake]
      exact hAfter
    simpa only [waitTime, List.getElem?_eq_none hLength, Option.getD_none, abs_zero] using hB

/-- Signed free flight at a sequence of dates preserves entry data and commutes
with the conversion to energy amplitudes. -/
theorem orbit_entry_flight {c : Constants} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (h : BroadEntry c L b x) (T : ℕ → ℝ) :
    BroadEntry c L b (fun n => freeFlight (T n) (x n)) ∧
      (∀ n, toEnergy c (freeFlight (T n) (x n)) = freeFlight (T n) (toEnergy c (x n))) := by
  have hEnergy (n : ℕ) :
      toEnergy c (freeFlight (T n) (x n)) = freeFlight (T n) (toEnergy c (x n)) :=
    toEnergy_flight c (T n) (x n)
  refine ⟨?_, hEnergy⟩
  have hWeight (m n : ℕ) :
      weightAmp (labelWeight m) (freeFlight (T n) (x n)) =
        freeFlight (T n) (weightAmp (labelWeight m) (x n)) :=
    softBall_weight_flight (labelWeight m) (T n) (x n)
  obtain ⟨K, hK, hInterval⟩ := h.intervals
  refine ⟨⟨fun n => freeFlight_valid (T n) (h.input.valid n), ?_, ?_⟩, ⟨K, hK, ?_⟩⟩
  · intro n m
    rw [hWeight]
    exact freeFlight_valid (T n) (h.input.weighted n m)
  · intro m
    obtain ⟨D, hD, hPrice⟩ := h.input.size m
    refine ⟨D, hD, hPrice.mono fun n hn => ?_⟩
    rwa [hWeight, normAmp_flight]
  · filter_upwards [hInterval] with n hn lo hi h₀ h₁ h₂ h₃
    rw [hEnergy, ← flight_indicator, normAmp_flight]
    exact hn lo hi h₀ h₁ h₂ h₃

end QG.Scalar.Dynamics.Einstein
