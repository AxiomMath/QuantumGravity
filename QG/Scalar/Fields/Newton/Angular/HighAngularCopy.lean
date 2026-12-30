import QG.Scalar.Fields.Newton.Readings.HighPhaseLegs
import QG.Scalar.Fields.Newton.Activation.NewtonOrderedCopy
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

/-! The two-copy symbol when the ordered angle and defect transitions are off. -/

noncomputable section

open scoped Polynomial

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private orderedVector from QG.Scalar.Fields.Newton.Activation.NewtonOrderedLeg
open private trialOrderedMeasuredAngle from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements
open private trialOrderedHeight trialOrderedDamping from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private abbrev E := ↥freeSpace

/-- When both measured transition inputs are nonpositive, the signed
two-copy correction vanishes and only the damped first mass term remains. -/
theorem high_angular_copy (c : Constants) {a b : ℝ} (ha : 0 < a) (_hb : 0 < b)
    (j : ℕ) (p H : ℝ[X]) (v : Fin 5 → ℝ) (w : ℝ × ℝ × ℝ) (q₂ : ℝ) :
    let z := newtonOrderedPoint v
    let g := newtonOrderedCopyValue c a j b p H z w
    let D := v 0 ^ 2 - (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)
    16 * D ≤ a ^ 2 → trialOrderedHeight b * D ≤ a ^ 2 →
    g + 1/7 * trialOrderedSineSymbol a z ^ 2 * (g - q₂) =
      c.mass⁻¹ ^ 2 * (1 - trialOrderedDamping j) *
        (1 - 3 * Real.exp (-(j : ℝ))) * p.eval w.1 := by
  intro z g D hAngle hDefect
  have hD : z.1 ^ 2 - z.2.1 ^ 2 = D := by
    change v 0 ^ 2 - ‖orderedVector v‖ ^ 2 = _
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rfl
  have hAngle' : 16 * (D / a ^ 2) - 1 ≤ 0 := by
    rw [sub_nonpos, ← mul_div_assoc, div_le_iff₀ (pow_pos ha 2), one_mul]
    exact hAngle
  have hDefect' : trialOrderedHeight b * (D / a ^ 2) - 1 ≤ 0 := by
    rw [sub_nonpos, ← mul_div_assoc, div_le_iff₀ (pow_pos ha 2), one_mul]
    exact hDefect
  have hSine : trialOrderedSineSymbol a z = 0 := by
    rw [trialOrderedSineSymbol, trialOrderedMeasuredAngle, hD,
      Real.smoothTransition.zero_of_nonpos hAngle', mul_zero, Real.sin_zero]
  have hDefectZero : trialOrderedDefectSymbol a (trialOrderedHeight b) z = 0 := by
    rw [trialOrderedDefectSymbol, hD, Real.smoothTransition.zero_of_nonpos hDefect']
  have hGate (m : ℝ) : newtonGateValue a (trialOrderedHeight b) H z m = 0 := by
    simp [newtonGateValue, hSine, hDefectZero]
  simp only [g, newtonOrderedCopyValue, newtonBiasedCopyValue, hGate, hSine, newtonCopyValue,
    zero_pow (by decide : 2 ≠ 0), sub_zero, one_pow, one_mul, zero_mul, mul_zero, add_zero]
  ring

private theorem first_edge_theta (F : Profiles) (j : ℕ) (w : ℝ) :
    trialThetaAtLowerEdge F j 1 w = theta F j w := by
  unfold trialThetaAtLowerEdge theta
  rw [div_one]
  by_cases hw : w ≤ 0
  · rw [ite_eq_left hw, F.stepLower _
      ((mul_nonpos_of_nonpos_of_nonneg hw (Real.exp_pos _).le).trans zero_le_one), zero_mul]
  rw [ite_eq_right hw]
  by_cases hw₁ : w ≤ 1
  · let B := 8 * Real.log (bandScale j)
    have hB : 0 ≤ B := by
      dsimp only [B, bandScale]
      rw [Real.log_exp]
      positivity
    have hLog := Real.log_nonpos (lt_of_not_ge hw).le hw₁
    have hLow : (Real.log w - B) / B ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hLog.trans hB)) hB
    have hLow' : (Real.log (max 1 w) - B) / B ≤ 0 := by
      rw [max_eq_left hw₁, Real.log_one]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hB) hB
    change _ * Real.cos (F.turn ((Real.log (max 1 w) - B) / B)) =
      _ * Real.cos (F.turn ((Real.log w - B) / B))
    rw [F.turnLower _ hLow', F.turnLower _ hLow]
  · rw [trialUpperEdge, max_eq_right (le_of_not_ge hw₁)]

private theorem strong_reading_congr {c : Constants} {L r κ₁ κ₂ : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    {w₁ w₂ : Space3 → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (h₁ : ∀ k, |w₁ k| ≤ κ₁ * (c.hbar * ‖k‖)) (h₂ : ∀ k, |w₂ k| ≤ κ₂ * (c.hbar * ‖k‖))
    (he : w₁ = w₂) (x : E) :
    newtonStrongReading hL hr hκ₁ hw₁ h₁ x = newtonStrongReading hL hr hκ₂ hw₂ h₂ x := by
  subst w₂
  rfl

/-- At the first edge the ordered energy and momentum coordinates are
the activation energy and momentum coordinates on the whole strong space. -/
theorem high_angular_copy_deficit {c : Constants} {M : UpperMesh}
    (d : Design c M) (F : Profiles) (i : ℕ) {L h : ℝ}
    (hr : 0 < scale i) (hL : 0 < L) (hh : 1 ≤ h) (x : ↥freeSpace) :
    let j := d.windows.stage (scale i)
    let v (k : Fin 5) := highPhaseOrdered c F j 1 hr hL hh k x
    let p (k : Fin 7) := highPhaseActivation d F i hL k x
    v 0 ^ 2 - (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) =
      p 2 ^ 2 - (p 4 ^ 2 + p 5 ^ 2 + p 6 ^ 2) := by
  intro j v p
  have hCoord {s : Fin 5} {t : Fin 7}
      (he : newtonOrderedLeg c F j 1 (scale i) h s = highExteriorReadLeg d F i t.succ) :
      v s = p t := by
    dsimp only [v, p, highPhaseOrdered, highPhaseActivation]
    exact strong_reading_congr hL hr _ _ _ _ _ _ he x
  have h0 : v 0 = p 2 := by
    apply hCoord
    funext k
    simp only [newtonOrderedLeg, highExteriorReadLeg, Fin.cases_succ, newtonActivationLeg, first_edge_theta]
    rfl
  have h1 : v 1 = p 4 := by
    apply hCoord
    funext k
    simp only [newtonOrderedLeg, highExteriorReadLeg, Fin.cases_succ, newtonActivationLeg, first_edge_theta]
    rfl
  have h2 : v 2 = p 5 := by
    apply hCoord
    funext k
    simp only [newtonOrderedLeg, highExteriorReadLeg, Fin.cases_succ, newtonActivationLeg, first_edge_theta]
    rfl
  have h3 : v 3 = p 6 := by
    apply hCoord
    funext k
    simp only [newtonOrderedLeg, highExteriorReadLeg, Fin.cases_succ, newtonActivationLeg, first_edge_theta]
    rfl
  rw [h0, h1, h2, h3]

end QG.Scalar.Fields
