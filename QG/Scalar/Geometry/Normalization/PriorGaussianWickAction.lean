import QG.Scalar.Geometry.Normalization.PriorGaussianWickUniform
import QG.Boson.PhaseLimit
import QG.Recognition.Readings

/-! Phase and generator bounds for the commuting Wick term on the actual prior. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 512

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration Recognition

variable {p : Prior} {n : ℕ} {S : Tangent}

private theorem phase_linear_error (t s : ℝ) :
    ‖wave t s - 1 - Complex.I * (t : ℂ) * (s : ℂ)‖ ≤ 2 * t ^ 2 * s ^ 2 := by
  let z := Complex.I * (t : ℂ) * (s : ℂ)
  have hz : ‖z‖ = |t * s| := by simp [z, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have he : wave t s = Complex.exp z := by
    unfold wave z
    congr 1
    push_cast
    ring
  rw [he]
  change ‖Complex.exp z - 1 - z‖ ≤ _
  have h : ‖Complex.exp z - 1 - z‖ ≤ 2 * ‖z‖ ^ 2 := by
    by_cases hh : ‖z‖ ≤ 1
    · have h := Complex.norm_exp_sub_one_sub_id_le hh
      linarith only [h, sq_nonneg ‖z‖]
    · have h₁ := wave_sub_bound t s 0
      rw [he, show wave t 0 = 1 by simp [wave], sub_zero, ← abs_mul, ← hz] at h₁
      have h₂ := mul_le_mul_of_nonneg_right (le_of_not_ge hh) (norm_nonneg z)
      rw [one_mul, ← pow_two] at h₂
      linarith only [norm_sub_le (Complex.exp z - 1) z, h₁, h₂]
  simpa only [hz, sq_abs, mul_pow, mul_assoc] using h

theorem phase_integral_error {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {u : X → ℝ}
    (hu : MemLp u 2 μ) (t : ℝ) :
    ‖(∫ x, wave t (u x) ∂μ) - 1 - Complex.I * (t : ℂ) * (∫ x, u x ∂μ : ℝ)‖ ≤
      2 * t ^ 2 * ∫ x, u x ^ 2 ∂μ := by
  have hi₀ : Integrable (fun x => (u x : ℂ)) μ :=
    (hu.integrable (by norm_num : (1 : ENNReal) ≤ 2)).ofReal
  have hi₁ : Integrable (fun x => wave t (u x)) μ :=
    Integrable.of_bound ((waveBB t).1.comp_aemeasurable hu.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      1 (ae_of_all _ fun x => (waveNorm t (u x)).le)
  let D := fun x => wave t (u x) - 1 - Complex.I * (t : ℂ) * (u x : ℂ)
  have hD : Integrable D μ := (hi₁.sub (integrable_const _)).sub (hi₀.const_mul _)
  have he : (∫ x, D x ∂μ) =
      (∫ x, wave t (u x) ∂μ) - 1 - Complex.I * (t : ℂ) * (∫ x, u x ∂μ : ℝ) := by
    have hdiff : Integrable (fun x => wave t (u x) - 1) μ := hi₁.sub (integrable_const _)
    have hlin : Integrable (fun x => (Complex.I * (t : ℂ)) * (u x : ℂ)) μ := hi₀.const_mul _
    unfold D
    rw [integral_sub hdiff hlin, integral_sub hi₁ (integrable_const (1 : ℂ)),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_complex_ofReal]
  rw [← he, ← integral_const_mul]
  exact (norm_integral_le_integral_norm D).trans
    (integral_mono hD.norm (hu.integrable_sq.const_mul _) (fun x => phase_linear_error t (u x)))

/-- A signed Gaussian's expectation of the full Wick phase has the
expected linear term and a quantitative quadratic remainder. -/
theorem white_prior_wickAction_error {H : Hilbert} (F : Sectors H) (D : Difference p n S)
    (ρ : State H) {L : ℝ} (hL : 0 < L) (b : WhiteBasis)
    (hρ : ∀ f, Amplitude f → ρ.read (unitaryOp (F.displacement (dilate L f))) =
      Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    (P : WickForm) (t : ℝ) :
    let C := whiteCovarianceBound D L
    let M := (∑ l, D.weight l * P.B (shift (dilate L (D.dir l))) (shift (dilate L (D.dir l)))) + P.r
    ‖ρ.read (unitaryOp (P.action F b t)) - 1 - Complex.I * (t : ℂ) * (M : ℂ)‖ ≤
      2 * t ^ 2 *
        (2 * C ^ 2 * (∑' ij : ℕ × ℕ, P.matrix b ij.1 ij.2 ^ 2) + C * ‖P.L‖ ^ 2 +
        (|P.r| + ‖P.B‖ * (C - 1)) ^ 2) := by
  intro C M
  have hread : Tendsto (fun k => ρ.read (unitaryOp (P.step F b t k))) atTop
      (𝓝 (ρ.read (unitaryOp (P.action F b t)))) :=
    readLimit (M := 1) ρ (fun k => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun v => by change ‖P.step F b t k v‖ ≤ _; simp)) (P.tendsto F b t)
  have hmean := white_prior_wickMean_tendsto F D ρ hL b hρ P
  have hlim := ((hread.sub_const 1).sub ((Complex.continuous_ofReal.tendsto M).comp hmean |>.const_mul
    (Complex.I * (t : ℂ)))).norm
  apply le_of_tendsto hlim
  filter_upwards with k
  have hf : IsBoundedBorel (wave t ∘ P.poly b k) := bb_comp (waveBB t) (P.measurable b k)
  have he : unitaryOp (P.step F b t k) = (F.joint b k).bounded (wave t ∘ P.poly b k) := rfl
  rw [he, QG.Witness.readSpectral _ _ hf]
  have hLp : MemLp (P.poly b k) 2 (QG.Witness.stateLaw ρ (F.joint b k)) := by
    rw [white_prior_law F D ρ hL b k hρ]
    exact gaussian_wickPoly_memLp _ (fun i j => P.matrix b i.val j.val) _ _
  exact (phase_integral_error hLp t).trans
    (mul_le_mul_of_nonneg_left (white_prior_wickSquare_bound F D ρ hL b hρ P k) (by positivity))

end QG.Scalar.Geometry.PriorGaussian
