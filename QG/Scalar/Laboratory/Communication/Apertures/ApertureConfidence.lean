import QG.Scalar.Laboratory.Communication.Apertures.CoherentRadius
import QG.Recognition.Records

/-! Aperture confidence follows from the occupation budget of the measured
frame and the miss budget for the physical conjugated plane. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexOrder ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory.ApertureConfidence

open ScalarModel ScalarModel.Lab Recognition CoherentRadius

variable {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}

/-- Total physical number moment in the given frame, with an infinite
value allowed for a state outside the finite moment domain. -/
def occupationMoment (A : OscFrame w (Fin d)) (ρ : State x.H) : ℝ≥0∞ :=
  ∑' i : ℕ, ∑' a : Fin d → ℕ,
    ENNReal.ofReal ((∑ k, (a k : ℝ)) * ‖(A.V a).toContinuousLinearMap.adjoint (ρ.vec i)‖ ^ 2)

private theorem event_quadratic_nonneg {H K : Hilbert} (M : Operation H K) (v : H.E) :
    0 ≤ (⟪v, M.pull 1 v⟫_ℂ).re := by
  let B : Fin 1 → Fin 1 → Op K := fun _ _ => 1
  have hB : MatrixPositive B := by
    intro u
    simp only [B, Fin.sum_univ_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.nonneg_iff,
      Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_nonneg _, trivial⟩
  have h := M.cp 1 B hB (fun _ => v)
  exact (Complex.nonneg_iff.mp (by simpa only [B, Fin.sum_univ_one] using h)).1

private theorem occupation_weights (A : OscFrame w (Fin d)) (ρ : State x.H) :
    (∑' i : ℕ, ∑' a : Fin d → ℕ, ENNReal.ofReal (((d : ℝ) + ∑ k, (a k : ℝ)) *
      ‖(A.V a).toContinuousLinearMap.adjoint (ρ.vec i)‖ ^ 2)) =
      (d : ℝ≥0∞) + occupationMoment A ρ := by
  let m (i : ℕ) (a : Fin d → ℕ) := ‖(A.V a).toContinuousLinearMap.adjoint (ρ.vec i)‖ ^ 2
  have hn (i : ℕ) : (∑' a, ENNReal.ofReal (m i a)) = ENNReal.ofReal (‖ρ.vec i‖ ^ 2) := by
    have h := QG.Scalar.Laboratory.columnCoefficients_hasSum A.toColumns (ρ.vec i)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable, h.tsum_eq]
  have hRow (i : ℕ) :
      (∑' a : Fin d → ℕ, ENNReal.ofReal (((d : ℝ) + ∑ k, (a k : ℝ)) * m i a)) =
        (d : ℝ≥0∞) * ENNReal.ofReal (‖ρ.vec i‖ ^ 2) +
          ∑' a : Fin d → ℕ, ENNReal.ofReal ((∑ k, (a k : ℝ)) * m i a) := by
    have hSplit (a : Fin d → ℕ) :
        ENNReal.ofReal (((d : ℝ) + ∑ k, (a k : ℝ)) * m i a) =
          (d : ℝ≥0∞) * ENNReal.ofReal (m i a) +
            ENNReal.ofReal ((∑ k, (a k : ℝ)) * m i a) := by
      rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
    simp_rw [hSplit, ENNReal.tsum_add, ENNReal.tsum_mul_left, hn]
  change (∑' i, ∑' a : Fin d → ℕ, ENNReal.ofReal (((d : ℝ) + ∑ k, (a k : ℝ)) * m i a)) =
    (d : ℝ≥0∞) + _
  simp_rw [hRow, ENNReal.tsum_add, ENNReal.tsum_mul_left]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg ‖ρ.vec i‖) ρ.trace_one.summable,
    ρ.trace_one.tsum_eq, ENNReal.ofReal_one, mul_one]
  rfl

/-- The actual aperture reading probability, summed over the normal state. -/
theorem aperture_radius_tail (Z : Aperture w j d) (ρ : State x.H) :
    ENNReal.ofReal ((Z.POVM.event () {z | Z.R ^ 2 < radiusSq z}).probability ρ) ≤
      ((d : ℝ≥0∞) + occupationMoment Z.modes ρ) / ENNReal.ofReal (Z.R ^ 2) := by
  let M := Z.POVM.event () {z | Z.R ^ 2 < radiusSq z}
  have hR : 0 < Z.R := lt_of_lt_of_le zero_lt_one Z.finite.1
  have hs := Complex.hasSum_re (readSum ρ (M.pull 1))
  change ENNReal.ofReal (ρ.read (M.pull 1)).re ≤ _
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun i => event_quadratic_nonneg M (ρ.vec i)) hs.summable]
  refine (ENNReal.tsum_le_tsum fun i =>
    coherent_radius_tail Z.modes Z.measured (ρ.vec i) hR).trans_eq ?_
  simp_rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR), div_eq_mul_inv, ENNReal.tsum_mul_right]
  rw [occupation_weights]

/-- The miss price and the radius price can be paid by separate bounds.
The record law supplies the measure of the actual coherent instrument. -/
theorem confidence_of_budgets (Z : Aperture w j d) (ρ : State x.H)
    {N miss ε : ℝ} (hN : 0 ≤ N)
    (hNumber : occupationMoment Z.modes ρ ≤ ENNReal.ofReal N)
    (hMiss : 1 - probability ρ (unitaryOp x.J * Z.P * (unitaryOp x.J).adjoint) ≤ miss)
    (hBudget : miss + ((d : ℝ) + N) / Z.R ^ 2 ≤ ε ^ 2) :
    confidence Z ρ ε := by
  obtain ⟨κ, hκ, hLaw⟩ := recordLaw Z.POVM ρ
  let D : Set (Readings d) := {z | Z.R ^ 2 < radiusSq z}
  have hD : MeasurableSet D := measurableSet_radiusTail Z.R
  have hR : 0 < Z.R := lt_of_lt_of_le zero_lt_one Z.finite.1
  have hTail : ENNReal.ofReal ((Z.POVM.event () D).probability ρ) ≤
      ENNReal.ofReal (((d : ℝ) + N) / Z.R ^ 2) := by
    rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR), ENNReal.ofReal_add (Nat.cast_nonneg _) hN,
      ENNReal.ofReal_natCast]
    exact (aperture_radius_tail Z ρ).trans
      (ENNReal.div_le_div_right (add_le_add_right hNumber _) _)
  have hReal : (κ ()).real D ≤ ((d : ℝ) + N) / Z.R ^ 2 := by
    rw [hLaw () D hD]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hTail
  exact ⟨κ (), ⟨hκ.isProbabilityMeasure (), hLaw ()⟩,
    (add_le_add hMiss hReal).trans hBudget⟩

end QG.Scalar.Measurements.Laboratory.ApertureConfidence
