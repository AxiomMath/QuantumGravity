import QG.Canonical.BlackHoles.ReferenceShell
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The rescaled one-leg phase and the two-sided collar gap. -/

noncomputable section

open Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Records.SmoothOutgoingHard

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smooth extension of the divided radial difference through zero width. -/
def radialDifference (P : E) (z : ℝ) (u : E) : ℝ :=
  (2 * ⟪P, u⟫_ℝ + z * ‖u‖ ^ 2) / (‖P + z • u‖ + ‖P‖)

theorem radialDifference_eq (P : E) (z : ℝ) (u : E) (hP : P ≠ 0) :
    ‖P + z • u‖ - ‖P‖ = z * radialDifference P z u := by
  have hden : 0 < ‖P + z • u‖ + ‖P‖ := add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr hP)
  unfold radialDifference
  rw [← mul_div_assoc, eq_div_iff hden.ne']
  have hsq := norm_add_sq_real P (z • u)
  rw [real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hsq
  nlinarith only [hsq]

theorem radialDifference_smooth :
    ContDiffOn ℝ ∞ (fun p : E × ℝ × E => radialDifference p.1 p.2.1 p.2.2)
      {p | p.1 ≠ 0 ∧ p.1 + p.2.1 • p.2.2 ≠ 0} := by
  let S : Set (E × ℝ × E) := {p | p.1 ≠ 0 ∧ p.1 + p.2.1 • p.2.2 ≠ 0}
  have hP : ContDiff ℝ ∞ (fun p : E × ℝ × E => p.1) := contDiff_fst
  have hz : ContDiff ℝ ∞ (fun p : E × ℝ × E => p.2.1) := contDiff_fst.comp contDiff_snd
  have hu : ContDiff ℝ ∞ (fun p : E × ℝ × E => p.2.2) := contDiff_snd.comp contDiff_snd
  have hV := hP.add (hz.smul hu)
  have hnum := ((contDiff_const (c := (2 : ℝ))).mul (hP.inner ℝ hu)).add (hz.mul ((contDiff_norm_sq ℝ).comp hu))
  have hden : ContDiffOn ℝ ∞ (fun p : E × ℝ × E => ‖p.1 + p.2.1 • p.2.2‖ + ‖p.1‖) S :=
    (hV.contDiffOn.norm ℝ (fun _ hp => hp.2)).add (hP.contDiffOn.norm ℝ (fun _ hp => hp.1))
  exact hnum.contDiffOn.div hden (fun p hp =>
    (add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr hp.1)).ne')

/-- Exact change of the literal quadratic phase under the paired-leg
rescaling. The base phase is independent of the measured variable. -/
theorem paired_phase_identity (P u x : E) {m w d₀ β : ℝ}
    (hm : 0 < m) (hP : P ≠ 0) :
    ⟪x, m • P + w • u⟫_ℝ + β * (d₀ + (‖m • P + w • u‖ - m * ‖P‖)) ^ 2 / 2 -
      (⟪x, m • P⟫_ℝ + β * d₀ ^ 2 / 2) =
    (w * (m + ‖x‖)) *
      (⟪(m + ‖x‖)⁻¹ • x, u⟫_ℝ +
        (β * m / (m + ‖x‖)) *
          (d₀ / m * radialDifference P (w / m) u +
            (w / m) / 2 * radialDifference P (w / m) u ^ 2)) := by
  have hmp : 0 < m + ‖x‖ := add_pos_of_pos_of_nonneg hm (norm_nonneg _)
  have hscale : m • P + w • u = m • (P + (w / m) • u) := by
    rw [smul_add, smul_smul]
    congr 2
    field_simp
  have hrad : ‖m • P + w • u‖ - m * ‖P‖ = w * radialDifference P (w / m) u := by
    rw [hscale, norm_smul, Real.norm_of_nonneg hm.le, ← mul_sub, radialDifference_eq _ _ _ hP]
    field_simp
  rw [hrad, inner_add_right]
  simp only [real_inner_smul_right, real_inner_smul_left]
  field_simp
  ring

/-- A uniform lower bound for the phase gradient on either radial collar,
with the energy error taken before dividing by the spatial scale. -/
theorem collar_gradient_gap (x u : E) {m b η d : ℝ}
    (hm : 0 < m) (hb : 0 < b) (hη : 0 < η) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 2 * m)
    (hu : ‖u‖ = 1) (hclose : b * |d - m| ≤ η * m / 2)
    (hout : η ≤ |‖x‖ / m - b|) :
    min (η / (2 * (1 + 4 * (b + 1)))) (1 / 4) * (m + ‖x‖) ≤ ‖x + (b * d) • u‖ := by
  have hdiff : |‖x‖ - b * d| ≤ ‖x + (b * d) • u‖ := by
    simpa only [norm_neg, norm_smul, hu, mul_one, Real.norm_of_nonneg (mul_nonneg hb.le hd₀), sub_neg_eq_add]
      using abs_norm_sub_norm_le x (-((b * d) • u))
  have hR : 0 ≤ ‖x‖ := norm_nonneg _
  let θ := η / (2 * (1 + 4 * (b + 1)))
  have hθ : 0 < θ := div_pos hη (by positivity)
  have hscale : 0 ≤ m + ‖x‖ := by positivity
  apply le_trans _ hdiff
  by_cases hsmall : ‖x‖ ≤ 4 * (b + 1) * m
  · have haway : η * m ≤ |‖x‖ - b * m| := by
      have heq : ‖x‖ / m - b = (‖x‖ - b * m) / m := by field_simp
      rw [heq, abs_div, abs_of_pos hm] at hout
      exact (le_div_iff₀ hm).mp hout
    have htri : |‖x‖ - b * m| ≤ |‖x‖ - b * d| + b * |d - m| := by
      rw [show ‖x‖ - b * m = (‖x‖ - b * d) + b * (d - m) by ring]
      simpa only [abs_mul, abs_of_pos hb] using abs_add_le (‖x‖ - b * d) (b * (d - m))
    have hθbound : θ * (m + ‖x‖) ≤ η * m / 2 := by
      have hbound : m + ‖x‖ ≤ (1 + 4 * (b + 1)) * m := by linarith only [hsmall]
      refine (mul_le_mul_of_nonneg_left hbound hθ.le).trans_eq ?_
      dsimp [θ]
      field_simp
    exact (mul_le_mul_of_nonneg_right (min_le_left θ (1/4)) hscale).trans
      (hθbound.trans (by linarith only [haway, hclose, htri]))
  · have hd : b * d ≤ 2 * b * m := by
      nlinarith only [mul_le_mul_of_nonneg_left hd₁ hb.le]
    have hr : 4 * (b + 1) * m < ‖x‖ := lt_of_not_ge hsmall
    have hmR : m ≤ ‖x‖ := by nlinarith only [hr, show 0 ≤ b * m from mul_nonneg hb.le hm.le, hm]
    have hfar : ‖x‖ / 2 ≤ ‖x‖ - b * d := by
      nlinarith only [hr, hd, hm]
    exact (mul_le_mul_of_nonneg_right (min_le_right θ (1/4)) hscale).trans
      ((show (1/4 : ℝ) * (m + ‖x‖) ≤ ‖x‖ / 2 by linarith only [hmR]).trans
        (hfar.trans (le_abs_self _)))

end QG.Scalar.Records.SmoothOutgoingHard
