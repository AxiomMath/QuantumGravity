import QG.Scalar.Scattering.Shifts.HardShiftMarkedPointwise
import QG.Scalar.Scattering.Shifts.HardShiftPhysicalSampling
import QG.Scalar.Scattering.Shifts.Shift

/-! The normalized jitter and cap average of the literal dated shift phase. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift
open private hardShift_cis_add hardShiftSamplePhaseFinite
  from QG.Scalar.Scattering.Shifts.HardShiftFreeSample

private theorem jitter_character (ν : ℝ) :
    (∫ b : ℝ, (jitter b : ℂ) * cis (-ν*b)) = shiftChar ν := by
  have hp : jitterBump = profile := funext fun b => (profile_eq_glue b).symm
  have h (b : ℝ) : (jitter b : ℂ) * cis (-ν*b) =
      (cis (-ν*b) * (profile b : ℂ)) / ((∫ v, profile v : ℝ) : ℂ) := by
    rw [jitter, hp, Complex.ofReal_div, div_mul_eq_mul_div, mul_comm (profile b : ℂ)]
  simp_rw [h, integral_div, shiftChar]

/-- The signed Fourier argument comes from subtracting the shifted incoming energy. -/
theorem hardShiftFreePhase_jitter (c : Constants) (t : ℝ) (k : Shell 3) (i : Fin 2)
    (n₀ : Angle) :
    (∫ b : ℝ, (jitter b : ℂ) * hardShiftFreePhase c t k i (b,n₀)) =
      cis (t * radius k / c.hbar * emissionAngle k i) *
        shiftChar ((t * radius k / c.hbar) / logFactor c k) := by
  let A := t * radius k / c.hbar
  have h (b : ℝ) : (jitter b : ℂ) * hardShiftFreePhase c t k i (b,n₀) =
      cis (A * emissionAngle k i) * ((jitter b : ℂ) * cis (-(A / logFactor c k)*b)) := by
    rw [hardShiftFreePhase, hardShift_shiftedEnergy_affine, hardShiftBaseEnergy, hardShiftJitterSlope]
    have he : t * (energy k - (energy k - radius k * emissionAngle k i +
        radius k / logFactor c k * b)) / c.hbar =
        A * emissionAngle k i + -(A / logFactor c k)*b := by
      dsimp [A]
      ring
    rw [he, hardShift_cis_add]
    ring
  simp_rw [h, integral_const_mul, jitter_character]
  rfl

/-- With the hard transport replaced by a constant, the literal sampling
guard retains the full normalized cap and jitter in the dated average. -/
theorem hardShiftFreePhase_sample_constant (c : Constants) (t : ℝ) (k : Shell 3) (i : Fin 2)
    (A : ℂ) (hcap : Canonical.HardShift.ratio k ≠ 0) (hdir : ‖direction k‖ = 1)
    (hfuture : ∀ b : ℝ, |b| < 1/2 → future (shifted c k i b)) :
    (∫ z : Sample, hardShiftFreePhase c t k i z *
      (if activeSample k z ∧ future (shifted c k i z.1) then
        ((jitter z.1 * angular (Canonical.HardShift.ratio k) (direction k) z.2 : ℝ) : ℂ) *
          A else 0)
      ∂sampleMeasure) =
      cis (t * radius k / c.hbar * emissionAngle k i) *
        shiftChar ((t * radius k / c.hbar) / logFactor c k) * A := by
  have hweight (z : Sample) :
      (if activeSample k z ∧ future (shifted c k i z.1) then
        ((jitter z.1 * angular (Canonical.HardShift.ratio k) (direction k) z.2 : ℝ) : ℂ) *
          A else 0) =
      ((jitter z.1 * angular (Canonical.HardShift.ratio k) (direction k) z.2 : ℝ) : ℂ) * A := by
    by_cases hz : activeSample k z
    · rw [ite_eq_left ⟨hz, hfuture _ hz.1⟩]
    · rw [ite_eq_right (fun h => hz h.1)]
      by_cases hb : |z.1| < 1/2
      · have ha : Canonical.HardShift.ratio k ^ 2 ≤ 1 - ⟪direction k, z.2.val⟫_ℝ :=
          le_of_not_gt fun h => hz ⟨hb,h⟩
        simp only [hardShift_angular_eq_zero _ _ _ hcap ha, mul_zero, Complex.ofReal_zero, zero_mul]
      · simp only [hardShift_jitter_eq_zero (le_of_not_gt hb), zero_mul, Complex.ofReal_zero]
  let n : Angle := ⟨direction k, by simpa only [Metric.mem_sphere, dist_zero_right] using hdir⟩
  let P (b : ℝ) := (jitter b : ℂ) * hardShiftFreePhase c t k i (b,n)
  let Q (a : Angle) : ℂ := angular (Canonical.HardShift.ratio k) (direction k) a
  have hP : (∫ b, P b) = cis (t * radius k / c.hbar * emissionAngle k i) *
      shiftChar ((t * radius k / c.hbar) / logFactor c k) :=
    hardShiftFreePhase_jitter c t k i n
  have hQ : (∫ a, Q a ∂phaseTwo) = 1 := by
    dsimp only [Q]
    rw [integral_complex_ofReal, angular_normalized _ _ hdir, Complex.ofReal_one]
  have hprod (z : Sample) : hardShiftFreePhase c t k i z *
      (((jitter z.1 * angular (Canonical.HardShift.ratio k) (direction k) z.2 : ℝ) : ℂ) * A) =
      (P z.1 * Q z.2) * A := by
    have he : hardShiftFreePhase c t k i z = hardShiftFreePhase c t k i (z.1,n) := rfl
    rw [Complex.ofReal_mul, he]
    dsimp only [P,Q]
    ring
  simp_rw [hweight, hprod, integral_mul_const]
  let : IsFiniteMeasure phaseTwo := hardShiftSamplePhaseFinite
  rw [sampleMeasure, integral_prod_mul P Q, hP, hQ, mul_one]

end QG.Scalar.Scattering
