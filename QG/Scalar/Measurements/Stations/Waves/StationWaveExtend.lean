import QG.Scalar.Measurements.Stations.Waves.StationWaveEvolution
import QG.Scalar.Measurements.Stations.Waves.StationWaveLast
import QG.Scalar.Measurements.Stations.Waves.StationWaveLpDerivative
import QG.Scalar.Measurements.Stations.Waves.StationWaveSlope

/-! One more strong derivative at the moving rim. -/

open Set Filter MeasureTheory

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The last trace is zero on the strip, so a jump in the next derivative
is allowed. Clipping the time at the moving rim dominates the difference
quotients on one bounded radial interval. -/
theorem StationWaveEvolution.extend {b t r : ℝ} {d : ℕ} {V Y : ℝ × ℝ → ℝ}
    {F : ℕ → ℝ → ℝ} {U : ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (h : StationWaveEvolution b t r d V Y F U) (hr : 0 ≤ r)
    (hs : ∀ x : ℝ, r < x → F (d+1) x = 0) :
    let S := Ioo t (b-r)
    ∃ W : ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ), (∀ j ≤ d+1, W j = U j) ∧
      ∀ j ≤ d+2, ContinuousOn (W j) S ∧
        (∀ s ∈ S, ⇑(W j s) =ᵐ[volume] fun x =>
          if 0 < x then stationWaveTime (stationWaveInside b Y) j (s,x) else 0) ∧
        (j < d+2 → ∀ s ∈ S, HasDerivAt (W j) (W (j+1) s) s) := by
  intro S
  have hLast := fun s (hs : s ∈ S) =>
    h.field.last s ⟨hs.1, hs.2.trans_le (sub_le_self _ hr)⟩
  obtain ⟨C,_,hBound⟩ := h.field.slope hr hs
  obtain ⟨P,hP,hDiff⟩ := stationWaveLpDerivative (I := S) isOpen_Ioo
    (U := U (d+1)) (f := stationWaveRestrict b Y (d+1)) (g := stationWaveRestrict b Y (d+2))
    (fun s hS => (h.representative (d+1) le_rfl s hS).trans ((hLast s hS).1 (d+1)).symm)
    (fun s hS => (hLast s hS).2.1) hBound (fun s hS => (hLast s hS).2.2)
  let W := fun j => if j ≤ d+1 then U j else P
  have hW (j : ℕ) (hj : j ≤ d+1) : W j = U j := ite_eq_left hj
  have hTop : W (d+2) = P := ite_eq_right (by omega)
  refine ⟨W,hW,?_⟩
  intro j hj
  rcases lt_or_eq_of_le hj with hj | rfl
  · have hj' := Nat.le_of_lt_succ hj
    rw [hW j hj']
    refine ⟨h.continuous j hj',h.representative j hj',?_⟩
    intro _ s hS
    rcases lt_or_eq_of_le hj' with hlt | rfl
    · rw [hW (j+1) hlt]
      exact h.derivative j hlt s hS
    · rw [hTop]
      exact (hDiff s hS).2
  · rw [hTop]
    exact ⟨hP,fun s hS => (hDiff s hS).1.trans ((hLast s hS).1 (d+2)),
      fun hlt => False.elim (lt_irrefl _ hlt)⟩

end QG.Scalar.Measurements.Stations
