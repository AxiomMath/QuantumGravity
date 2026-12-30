import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAnnularGateSum

/-! Charge the two count endpoints of a fixed shift. -/

noncomputable section
open scoped BigOperators Classical

namespace QG.Scalar.Fields

/-- Charge a row price, when available from either endpoint, to the
arithmetic mean of the squared-gate prices at those endpoints. -/
theorem responseCalibration_annularEndpoint_charge {g₁ g₂ a₁ a₂ m₁ m₂ R : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (h₁ : R ≤ m₁ * (Real.sqrt a₁ * Real.sqrt a₂))
    (h₂ : R ≤ m₂ * (Real.sqrt a₁ * Real.sqrt a₂)) :
    |g₁ * g₂| * R ≤ (g₁^2 * a₁ * m₁ + g₂^2 * a₂ * m₂) / 2 := by
  let u := |g₁| * Real.sqrt a₁ * Real.sqrt m₁
  let v := |g₂| * Real.sqrt a₂ * Real.sqrt m₂
  have hm : min m₁ m₂ ≤ Real.sqrt m₁ * Real.sqrt m₂ := by
    have h := mul_le_mul (min_le_left m₁ m₂) (min_le_right m₁ m₂) (le_min hm₁ hm₂) hm₁
    simpa only [← pow_two (min m₁ m₂), Real.sqrt_sq (le_min hm₁ hm₂), Real.sqrt_mul hm₁] using
      Real.sqrt_le_sqrt h
  have hR : R ≤ (Real.sqrt m₁ * Real.sqrt m₂) * (Real.sqrt a₁ * Real.sqrt a₂) := by
    have hmin : R ≤ min m₁ m₂ * (Real.sqrt a₁ * Real.sqrt a₂) := by
      rcases le_total m₁ m₂ with h | h
      · simpa only [min_eq_left h] using h₁
      · simpa only [min_eq_right h] using h₂
    exact hmin.trans (mul_le_mul_of_nonneg_right hm (by positivity))
  have hs (g a m : ℝ) (ha : 0 ≤ a) (hm : 0 ≤ m) :
      (|g| * Real.sqrt a * Real.sqrt m)^2 = g^2 * a * m := by
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt ha, Real.sq_sqrt hm]
  calc
    _ ≤ |g₁ * g₂| * ((Real.sqrt m₁ * Real.sqrt m₂) * (Real.sqrt a₁ * Real.sqrt a₂)) :=
      mul_le_mul_of_nonneg_left hR (abs_nonneg _)
    _ = u * v := by rw [abs_mul]; unfold u v; ring
    _ ≤ (u^2 + v^2) / 2 := by nlinarith only [sq_nonneg (u-v)]
    _ = _ := by rw [hs g₁ a₁ m₁ ha₁ hm₁, hs g₂ a₂ m₂ ha₂ hm₂]

/-- In a fixed shift, each source occurs once and each target occurs once.
Each diagonal price is charged at most once in the resulting bound. -/
theorem responseCalibration_annularShift_sum {ι κ : Type*}
    (A : Finset ι) (E : Finset κ) (left right : ι ↪ κ)
    (hLeft : A.map left ⊆ E) (hRight : A.map right ⊆ E)
    (g a m : κ → ℝ) (R : ι → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hm : ∀ k, 0 ≤ m k)
    (h₁ : ∀ d ∈ A, R d ≤ m (left d) * (Real.sqrt (a (left d)) * Real.sqrt (a (right d))))
    (h₂ : ∀ d ∈ A, R d ≤ m (right d) * (Real.sqrt (a (left d)) * Real.sqrt (a (right d)))) :
    (∑ d ∈ A, |g (left d) * g (right d)| * R d) ≤ ∑ k ∈ E, g k^2 * a k * m k := by
  let P (k : κ) := g k^2 * a k * m k
  have hP (k : κ) : 0 ≤ P k := mul_nonneg (mul_nonneg (sq_nonneg _) (ha k)) (hm k)
  have h (f : ι ↪ κ) (hf : A.map f ⊆ E) : (∑ d ∈ A, P (f d)) ≤ ∑ k ∈ E, P k := by
    rw [← Finset.sum_map A f P]
    exact Finset.sum_le_sum_of_subset_of_nonneg hf (fun k _ _ => hP k)
  calc
    _ ≤ ∑ d ∈ A, (P (left d) + P (right d)) / 2 :=
      Finset.sum_le_sum fun d hd => responseCalibration_annularEndpoint_charge
        (ha _) (ha _) (hm _) (hm _) (h₁ d hd) (h₂ d hd)
    _ = ((∑ d ∈ A, P (left d)) + (∑ d ∈ A, P (right d))) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ _ := by linarith only [h left hLeft, h right hRight]

end QG.Scalar.Fields
