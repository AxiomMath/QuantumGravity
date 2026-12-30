import QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedCaps
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardColour
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionTransfer

/-! The exterior part of the clipped physical square observable. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

open private positionEnergy_ignores from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionTransfer
open private face_energy_read from QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftFaces
open private freeTotal_eq_mass_mul mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false

private def exteriorSquareLeg (c : Constants) (T : ℝ) (q : Space3) : ℝ :=
  if T < frequency c q then clippedSquareLeg c.hbar q else 0

private theorem exteriorSquareLeg_measurable (c : Constants) (T : ℝ) :
    Measurable (exteriorSquareLeg c T) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul measurable_norm))
    (clippedSquareLeg_measurable c.hbar) measurable_const

/-- The clipped physical square summed over legs of frequency strictly above `T`. -/
def exteriorSquare (c : Constants) (T : ℝ) : SpinShellObservable ℝ :=
  positionEnergyObs (exteriorSquareLeg c T) (exteriorSquareLeg_measurable c T)

theorem exterior_square_radial (c : Constants) (T : ℝ) : colourRadialSpecies (exteriorSquare c T) := by
  intro n k l σ τ hNorm _
  change (∑ i, exteriorSquareLeg c T (k i)) = ∑ i, exteriorSquareLeg c T (l i)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun r : ℝ => if T < c.length * r then
    if r ≤ 2 then (c.hbar * r)^2 else 0 else 0) (hNorm i)

theorem exterior_square_ignores (c : Constants) (T : ℝ) {V : Set Space3}
    (hV : V ⊆ {k | frequency c k ≤ T}) : (exteriorSquare c T).ignoresActive V :=
  positionEnergy_ignores (exteriorSquareLeg_measurable c T) fun _ hq => ite_eq_right (not_lt_of_ge (hV hq))

theorem exterior_square_le (c : Constants) (T : ℝ) {n : ℕ} (k : Shell n) (σ : Spins n) :
    (exteriorSquare c T).value k σ ≤ (clippedSquare c.hbar).value n k := by
  change (∑ i, exteriorSquareLeg c T (k i)) ≤ ∑ i, clippedSquareLeg c.hbar (k i)
  apply Finset.sum_le_sum
  intro i _
  unfold exteriorSquareLeg
  split
  · exact le_rfl
  · unfold clippedSquareLeg
    split <;> positivity

/-- The omitted square is bounded by the physical frequency ceiling of
the omitted legs times the total physical energy. -/
theorem clipped_square_le_exterior (c : Constants) {T : ℝ} (hT : 0 ≤ T)
    {n : ℕ} (k : Shell n) (σ : Spins n) :
    (clippedSquare c.hbar).value n k ≤ (exteriorSquare c T).value k σ + c.mass*T*(freeTotal c.hbar k).1 := by
  have hMass : 0 < c.mass := mass_pos
  have hUnits (q : Space3) : c.mass * frequency c q = c.hbar * ‖q‖ := by
    simpa only [Body.energy, freeTotal_time, Fin.sum_univ_one] using
      (freeTotal_eq_mass_mul (c := c) (n := 1) (fun _ => q)).symm
  change (∑ i, clippedSquareLeg c.hbar (k i)) ≤
    (∑ i, exteriorSquareLeg c T (k i)) + c.mass*T*(freeTotal c.hbar k).1
  rw [freeTotal_time, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hEnergy : 0 ≤ c.hbar*‖k i‖ := mul_nonneg c.quantum.le (norm_nonneg _)
  have hRest : 0 ≤ c.mass*T*(c.hbar*‖k i‖) := mul_nonneg (mul_nonneg hMass.le hT) hEnergy
  by_cases hAbove : T < frequency c (k i)
  · rw [exteriorSquareLeg, ite_eq_left hAbove]
    exact le_add_of_nonneg_right hRest
  · rw [exteriorSquareLeg, ite_eq_right hAbove, zero_add, clippedSquareLeg]
    split
    · rw [pow_two]
      apply mul_le_mul_of_nonneg_right _ hEnergy
      rw [← hUnits]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt hAbove) hMass.le
    · exact hRest

theorem exterior_square_zero {c : Constants} {T S : ℝ} {v : completedHilbert.E}
    (hv : SquareCap c S v) : ((exteriorSquare c T).spectral completedSectors).P (Ioi S) v = 0 := by
  apply ((exteriorSquare c T).event_zero_iff completedSectors measurableSet_Ioi v).2
  intro n
  have hRead := (clippedSquare c.hbar).spectral_event completedSectors (Iic S) measurableSet_Iic n v
  unfold SquareCap clippedSquareSpectrum at hv
  rw [hv] at hRead
  filter_upwards [hRead] with k hk σ hAbove
  have hMiss : (clippedSquare c.hbar).value n k ∉ Iic S :=
    not_le.mpr ((mem_Ioi.mp hAbove).trans_le (exterior_square_le c T k σ))
  rw [ite_eq_right hMiss] at hk
  exact congrFun hk σ

theorem square_cap_of_exterior {c : Constants} {T D S : ℝ} {v : completedHilbert.E}
    (hT : 0 ≤ T) (hCap : ShiftCap c D v)
    (hExterior : ((exteriorSquare c T).spectral completedSectors).P (Ioi S) v = 0) :
    SquareCap c (S + c.mass*T*D) v := by
  have hZero := ((exteriorSquare c T).event_zero_iff completedSectors measurableSet_Ioi v).1 hExterior
  unfold ShiftCap at hCap
  unfold SquareCap clippedSquareSpectrum
  apply completedSectors.ext
  intro n
  have hRead := face_energy_read (c := c) (measurableSet_Iic (a := D)) v n
  rw [hCap] at hRead
  filter_upwards [hRead, hZero n, (clippedSquare c.hbar).spectral_event completedSectors _ measurableSet_Iic n v]
    with k hEnergy hExterior hSquare
  rw [hSquare]
  by_cases hk : completedSectors.wave n v k = 0
  · simp only [hk, ite_self]
  · obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hk
    have hD : (freeTotal c.hbar k).1 ≤ D := by
      by_contra h
      exact hσ ((hEnergy σ).trans (ite_eq_right h))
    have hS : (exteriorSquare c T).value k σ ≤ S :=
      le_of_not_gt fun h => hσ (hExterior σ (mem_Ioi.mpr h))
    have hMass : 0 < c.mass := mass_pos
    exact ite_eq_left (mem_Iic.mpr ((clipped_square_le_exterior c hT k σ).trans
      (add_le_add hS (mul_le_mul_of_nonneg_left hD (mul_nonneg hMass.le hT)))))

end QG.Scalar.Dynamics.Radiation
