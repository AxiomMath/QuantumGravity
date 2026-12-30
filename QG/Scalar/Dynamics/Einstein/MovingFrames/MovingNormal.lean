import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleMoving
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleError

noncomputable section

open Filter
open scoped ComplexConjugate Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale}

/-- Unit-price motion estimates extend to all admissible column prices
by homogeneity of the graph bounds and expansion. -/
theorem ScaleMotion.of_normal {A : ℕ → ℝ → Op H}
    (hStrong : ∀ᶠ n in atTop, ResponseStrong (A n))
    (hNormal : ∀ u, ScaleColumn E s 1 u →
      ∃ d y, ScaleColumn E s 1 (fun n => A n 0 (u n)) ∧
        ScaleColumn E s s.R d ∧ ScaleColumn E s (s.R * s.R) y ∧
        ∀ᶠ n in atTop, ResponseExpansion (fun t => A n t (u n)) (d n) (y n)) :
    ScaleMotion E s A := by
  refine ⟨hStrong, ?_⟩
  intro p u hu
  let z (n : ℕ) := (p n : ℂ)⁻¹ • u n
  obtain ⟨d, y, hValue, hFirst, hSecond, hExp⟩ := hNormal z hu.normalize
  have hRecover : (fun n => (p n : ℂ) • z n) =ᶠ[atTop] u := by
    filter_upwards [hu.norm (show (0 : ℝ) < 1 from zero_lt_one)] with n hn
    by_cases hp : p n = 0
    · have hu₀ : u n = 0 := norm_le_zero_iff.mp (by simpa only [hp, mul_zero] using hn)
      simp only [hp, Complex.ofReal_zero, zero_smul, hu₀]
    · simp only [z, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp), one_smul]
  refine ⟨fun n => (p n : ℂ) • d n, fun n => (p n : ℂ) • y n, ?_, ?_, ?_, ?_⟩
  · have hApply : (fun n => (p n : ℂ) • A n 0 (z n)) =ᶠ[atTop] fun n => A n 0 (u n) := by
      filter_upwards [hRecover] with n hn
      exact (map_smul (A n 0) (p n : ℂ) (z n)).symm.trans (congrArg (A n 0) hn)
    simpa only [mul_one] using (hValue.recover hu.1).congr hApply
  · simpa only [mul_comm p s.R] using hFirst.recover hu.1
  · simpa only [mul_left_comm p s.R, mul_comm p s.R] using hSecond.recover hu.1
  · filter_upwards [hExp, hRecover] with n hn huEq
    let L : H.E →L[ℝ] H.E := ((p n : ℂ) • (1 : Op H)).restrictScalars ℝ
    have hScaled : ResponseExpansion (fun t => (p n : ℂ) • A n t (z n))
        ((p n : ℂ) • d n) ((p n : ℂ) • y n) := by
      change ResponseExpansion (fun t => L (A n t (z n))) (L (d n)) (L (y n))
      unfold ResponseExpansion at hn ⊢
      simpa only [Function.comp_def, map_sub, map_smul] using (L.continuous.tendsto _).comp hn
    apply hScaled.congr (.of_forall fun t => ?_)
    exact (map_smul (A n t) (p n : ℂ) (z n)).symm.trans (congrArg (A n t) huEq)

/-- Removing the unit-modulus phase preserves the graph price at zero
in either direction. -/
theorem ScaleMoving.values {U : ℕ → ℝ → Unitary H H} {p : ℕ → ℝ} {u : ℕ → H.E}
    (h : ScaleMoving E s U) (hu : ScaleColumn E s p u) :
    ScaleColumn E s p (fun n => U n 0 (u n)) ∧
      ScaleColumn E s p (fun n => (U n 0).symm (u n)) := by
  obtain ⟨c, hc, hForward, hBackward⟩ := h
  obtain ⟨_, _, hValue, _, _, _⟩ := hForward.2 p u hu
  obtain ⟨_, _, hInverse, _, _, _⟩ := hBackward.2 p u hu
  have hNorm : ∀ᶠ n in atTop, ‖c n 0‖ ≤ 1 := .of_forall fun n => (hc n 0).le
  have hConjNorm : ∀ᶠ n in atTop, ‖conj (c n 0)‖ ≤ 1 := by
    simpa only [Complex.norm_conj] using hNorm
  have hCancel (n : ℕ) : conj (c n 0) * c n 0 = 1 := by
    rw [Complex.conj_mul', hc n 0]
    norm_num
  refine ⟨(hValue.smul zero_le_one hConjNorm).congr (.of_forall fun n => ?_),
    (hInverse.smul zero_le_one hNorm).congr (.of_forall fun n => ?_)⟩
  · change conj (c n 0) • (c n 0 • U n 0 (u n)) = _
    rw [smul_smul, hCancel, one_smul]
  · change c n 0 • (conj (c n 0) • (U n 0).symm (u n)) = _
    rw [smul_smul, mul_comm (c n 0), hCancel, one_smul]

end QG.Scalar.Fields
