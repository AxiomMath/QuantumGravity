import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideMeasured

/-! The seven signed placements and their finite annular summation. -/

noncomputable section
open MeasureTheory
open scoped BigOperators Classical InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Removal Recognition Scattering

/-- The first two positions belong to the outside pair. The following
five use the slots of the measured localized form. -/
abbrev ResponseCalibrationSevenSlots := Fin 2 ⊕ Fin 5

def responseCalibrationSevenScale (a t : ℝ) (s : Fin 3 → ℝ) : ResponseCalibrationSevenSlots → ℝ :=
  Sum.elim (fun _ => a) (responseCalibrationFiveScales t s)

def responseCalibrationSevenMark (out : ResponseCalibrationSevenSlots → Bool)
    (place i : ResponseCalibrationSevenSlots) : Option Bool :=
  if i = place then some (out i) else none

/-- The seven incident marks have exactly the signed unit-energy difference
of the original row. Physical energy additionally divides by the radius. -/
theorem responseCalibration_sevenMarks_sum (c : Constants)
    (out : ResponseCalibrationSevenSlots → Bool) (p : ResponseCalibrationSevenSlots → Space3) :
    (∑ place : ResponseCalibrationSevenSlots, ∏ i : ResponseCalibrationSevenSlots,
      responseCalibrationEnergyMark c (responseCalibrationSevenMark out place i) (p i)) =
      ∑ i : ResponseCalibrationSevenSlots, if out i then c.hbar * ‖p i‖ else -(c.hbar * ‖p i‖) := by
  apply Finset.sum_congr rfl
  intro place _
  have hProd : (∏ i : ResponseCalibrationSevenSlots,
      responseCalibrationEnergyMark c (responseCalibrationSevenMark out place i) (p i)) =
      responseCalibrationEnergyMark c (responseCalibrationSevenMark out place place) (p place) := by
    apply Finset.prod_eq_single place
    · intro i _ hi
      simp [responseCalibrationSevenMark, hi, responseCalibrationEnergyMark]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [hProd]
  cases h : out place <;> simp [responseCalibrationSevenMark, responseCalibrationEnergyMark, h]

private theorem responseCalibration_sevenScale_sum (a t : ℝ) (s : Fin 3 → ℝ) :
    (∑ i : ResponseCalibrationSevenSlots, responseCalibrationSevenScale a t s i) =
      2*a + 2*t + s 0 + s 1 + s 2 := by
  rw [Fintype.sum_sum_type]
  simp only [responseCalibrationSevenScale, Sum.elim_inl, Sum.elim_inr,
    responseCalibrationFiveScales, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

/-- Once the bounded-cut commutator is identified with its seven placed
integrals, their physical per-leg prices give the stage-wide factor.
The equality is an explicit premise on the actual compressed operators. -/
theorem responseCalibration_signedStage_of_identification {H : Hilbert}
    (E K : Op H) (x y : H.E) (c : Constants) {r a t C : ℝ}
    (hr : 0 ≤ r) (s : Fin 3 → ℝ)
    (F : ResponseCalibrationSevenSlots → Spins 1 → Space3 → ℂ)
    (hInstalled : ⟪y, ((E.comp K - K.comp E) : Op H) x⟫_ℂ =
      (r : ℂ) * ∑ i : ResponseCalibrationSevenSlots, ∑ d : Spins 1, ∫ b, F i d b)
    (hPrice : ∀ i : ResponseCalibrationSevenSlots,
      ‖∑ d : Spins 1, ∫ b, F i d b‖ ≤ (c.hbar * (2 * responseCalibrationSevenScale a t s i)) * C) :
    ‖⟪y, ((E.comp K - K.comp E) : Op H) x⟫_ℂ‖ ≤
      r * (2 * c.hbar * (2*a + 2*t + s 0 + s 1 + s 2)) * C := by
  rw [hInstalled, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
  calc
    _ ≤ r * ∑ i : ResponseCalibrationSevenSlots, ‖∑ d : Spins 1, ∫ b, F i d b‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hr
    _ ≤ r * ∑ i : ResponseCalibrationSevenSlots, (c.hbar * (2 * responseCalibrationSevenScale a t s i)) * C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hPrice i) hr
    _ = _ := by
      rw [← Finset.sum_mul]
      simp_rw [show ∀ z : ℝ, c.hbar * (2*z) = (2*c.hbar)*z from fun _ => by ring]
      rw [← Finset.mul_sum, responseCalibration_sevenScale_sum]
      ring

/-- The double annular sum in the commutator computation uses the same list and weights on
both sides of each diagonal sector. -/
theorem responseCalibration_annularDoubleCost {ι : Type*} (A : Finset ι) (a p : ι → ℝ) :
    let mass := ∑ i ∈ A, p i
    let energy := ∑ i ∈ A, a i * p i
    (∑ i ∈ A, ∑ j ∈ A, p i * p j * (1 + a i + a j)) = mass ^ 2 + 2 * mass * energy := by
  intro mass energy
  have hRow (i : ι) :
      (∑ j ∈ A, p i * p j * (1 + a i + a j)) =
        p i * mass + (a i * p i) * mass + p i * energy := by
    simp only [mass, energy, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hRow, Finset.sum_add_distrib, ← Finset.sum_mul]
  change mass * mass + energy * mass + mass * energy = _
  ring

end QG.Scalar.Fields
