import QG.Scalar.Scattering.SoftLimits.Packets.SoftObservation
import QG.Scalar.Scattering.SoftLimits.Packets.SoftJitter
import QG.Scalar.Scattering.SoftLimits.Packets.SoftFrequency

/-! Uniform clock comparison for each of the two emitting lines. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

variable {ι : Type*} {d : Filter ι} {a : ι → ℝ} {p : ι → Shell 2} {l : ι → Space3}
  {p₀ : Shell 2} {l₀ : Space3}

/-- On the physical soft dilation the affine jitter gives precisely the
complement of the canonical formation coefficient, up to a term tending
to zero uniformly in the signed clock. -/
theorem hardShiftFreePhase_formation (c : Constants)
    (ha : Tendsto a d (𝓝[>] 0)) (hp : Tendsto p d (𝓝 p₀)) (hl : Tendsto l d (𝓝 l₀))
    (hP : total p₀ ∈ futureCone) (t : ι → ℝ) (i : Fin 2) :
    Tendsto (fun n => let k := softShiftShell (a n) (p n) (l n)
      cis (t n * radius k / c.hbar * emissionAngle k i) *
        shiftChar ((t n * radius k / c.hbar) / logFactor c k) -
        (1 - formation c (a n) (some (t n)) (p n i) (l n))) d (𝓝 0) := by
  let k (n) := softShiftShell (a n) (p n) (l n)
  let w (n) := a n^6 * t n * ‖l n‖ / c.hbar
  let angle (n) := 1 - ⟪unitDirection (p n i),unitDirection (l n)⟫_ℝ
  let L (n) := 1 + |Real.log (a n)|
  let δ (n) := L n * (emissionAngle (k n) i - angle n)
  let ρ (n) := L n / logFactor c (k n)
  refine (shiftChar_phase_compare (fun n => w n / L n) (fun n => w n * angle n)
    δ ρ (softShiftShell_angle ha hp hl hP i) (softShiftShell_log c ha hp hl hP)).congr' ?_
  filter_upwards [ha.eventually self_mem_nhdsWithin] with n hn
  have hL : L n ≠ 0 := by unfold L; positivity
  have hr : t n * radius (k n) / c.hbar = w n := by
    rw [softShiftShell_radius (show 0 < a n from hn)]
    unfold w
    ring
  have hθ : w n * angle n + w n / L n * δ n = w n * emissionAngle (k n) i := by
    unfold δ
    rw [← mul_assoc,div_mul_cancel₀ _ hL]
    ring
  have hu : w n / L n * ρ n = w n / logFactor c (k n) := by
    unfold ρ
    rw [← mul_div_assoc,div_mul_cancel₀ _ hL]
  dsimp only
  rw [hθ,hu,hr]
  simp only [formation,sub_sub_cancel]
  rfl

/-- The result uses the actual caps and jitter measure for all samples
of a constant hard factor. In particular no relation between the two
laboratory dates is needed in the comparison. -/
theorem hardShiftFreePhase_sample_formation (c : Constants) {B : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (ha : Tendsto a d (𝓝[>] 0)) (hp : Tendsto p d (𝓝 p₀)) (hl : Tendsto l d (𝓝 l₀))
    (hP : total p₀ ∈ futureCone) (hL : l₀ ≠ 0) (t : ι → ℝ) (i : Fin 2)
    {U : ι → ℂ} {U₀ : ℂ} (hU : Tendsto U d (𝓝 U₀)) :
    Tendsto (fun n => let k := softShiftShell (a n) (p n) (l n)
      (∫ z : Sample, hardShiftFreePhase c (t n) k i z *
        (if activeSample k z ∧ future (shifted c k i z.1) then
          ((jitter z.1 * angular (Canonical.HardShift.ratio k) (direction k) z.2 : ℝ) : ℂ) *
            U n else 0) ∂sampleMeasure) -
      (1 - formation c (a n) (some (t n)) (p n i) (l n)) * U n) d (𝓝 0) := by
  have h := (hardShiftFreePhase_formation c ha hp hl hP t i).mul hU
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [softShiftShell_window c hB hsmall ha hp hl hP hL] with n hn
  obtain ⟨_,hk,hr,hf⟩ := hn
  dsimp only
  rw [hardShiftFreePhase_sample_constant c (t n) _ i (U n) hr.1.ne' hk.2.2.1 (hf i),sub_mul]

end QG.Scalar.Scattering
