import QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
import QG.Scalar.Geometry.Radial.Evolution.RadialContinuation
import QG.Scalar.Geometry.Normalization.Vacuum
import QG.Boson.LegActions

/-! Fourier qualification and the compact orbit of the actual native dilation. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology NNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical.BH
open QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule active r units)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

open private amplitude_congr xWeight_congr
  from QG.Scalar.Geometry.Spacetime.Restart

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem scalarAmp_toEnergy_eq_ae {y : Amp} (hy : ScalarOnly y) :
    toEnergy units (scalar (toAmp units y)) =ᵐ[volume] y := by
  filter_upwards [hy, energy_amp_ae y] with k hscalar hEnergy
  funext i
  rcases i with ⟨i, j⟩ | ⟨⟩
  · simp only [toEnergy, weightedAmp, Pi.smul_apply, scalar, Sum.elim_inl, smul_zero]
    exact (hscalar i j).symm
  · exact congrFun hEnergy sc

/-- The selected entrance reference has a valid native amplitude and
every Fourier energy order after scalarization and conversion back. -/
theorem continuation_scalar_reference_fourier (A : Continuation g J) (t : ℝ) :
    Amplitude (toAmp units (A.y t)) ∧
    (toEnergy units (scalar (toAmp units (A.y t))) =ᵐ[volume] A.y t) ∧
    SmoothEnergy (toEnergy units (scalar (toAmp units (A.y t)))) := by
  obtain ⟨hScalar, hSmooth, hAmp, _⟩ := A.lift t
  have hRef := scalarAmp_toEnergy_eq_ae hScalar
  exact ⟨hAmp, hRef, fun m => (amplitude_congr (xWeight_congr hRef)).mpr (hSmooth m)⟩

private theorem active_ratio (R : ℝ) (j : ℕ) (h : active R j) :
    R / r j ∈ Icc (1 / 4 : ℝ) 4 := by
  have hj : 0 < r j := by unfold r; positivity
  exact ⟨(le_div_iff₀ hj).mpr (by linarith [h.2]), (div_le_iff₀ hj).mpr (by linarith [h.1])⟩

private theorem real_amplitude_smul (a : ℝ) {w : Amp} (hw : Amplitude w) :
    Amplitude (a • w) := by
  simpa only [Complex.coe_smul] using amplitude_smul (a : ℂ) hw

private theorem native_scalar_energy (f : Amp) {L : ℝ} (hL : 0 < L) :
    toEnergy units (scalar (L • dilate L f)) =
      Real.sqrt L • dilate L (toEnergy units (scalar f)) := by
  funext k i
  rcases i with ⟨i, j⟩ | ⟨⟩
  · change Real.sqrt (units.hbar * ‖k‖) • (0 : ℂ) =
      Real.sqrt L • ((L ^ (3 / 2 : ℝ) : ℝ) * (Real.sqrt (units.hbar * ‖L • k‖) • (0 : ℂ)))
    simp
  · change Real.sqrt (units.hbar * ‖k‖) •
      (L • ((L ^ (3 / 2 : ℝ) : ℝ) * f (L • k) sc)) =
      Real.sqrt L • ((L ^ (3 / 2 : ℝ) : ℝ) * (Real.sqrt (units.hbar * ‖L • k‖) • f (L • k) sc))
    rw [norm_smul, Real.norm_of_nonneg hL.le,
      show units.hbar * (L * ‖k‖) = L * (units.hbar * ‖k‖) by ring, Real.sqrt_mul hL.le]
    simp only [Complex.real_smul, Complex.ofReal_mul]
    calc
      _ = (↑(L ^ (3 / 2 : ℝ)) : ℂ) * (L : ℂ) *
          (↑(Real.sqrt (units.hbar * ‖k‖)) : ℂ) * f (L • k) sc := by ring
      _ = _ := by
        have hSq : (↑(Real.sqrt L) : ℂ) * ↑(Real.sqrt L) = ↑L := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hL.le]
        rw [← hSq]
        ring

private theorem dilate_fourier_bound {L : ℝ} (hL : L ∈ Icc (1 / 4 : ℝ) 4)
    {m : ℕ} {y : Amp} (hy : X m y) :
    X m (dilate L y) ∧ xNorm m (dilate L y) ≤ 4 ^ m * xNorm m y := by
  have hp : 0 < L := lt_of_lt_of_le (by norm_num) hL.1
  let w (k : Space3) := bracket (L⁻¹ • k) ^ m
  have hw : Measurable w := by dsimp [w, bracket]; fun_prop
  have h₄ : L⁻¹ ≤ 4 := by
    rw [← one_div, div_le_iff₀ hp]
    linarith [hL.1]
  have hBracket (k : Space3) : 0 ≤ ScalarModel.bracket k := Real.sqrt_nonneg _
  have hSq (k : Space3) : ScalarModel.bracket k ^ 2 = 1 + ‖k‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hb (k : Space3) : |w k| ≤ 4 ^ m * bracket k ^ m := by
    have hb' : bracket (L⁻¹ • k) ≤ 4 * bracket k := by
      apply (sq_le_sq₀ (hBracket _) (mul_nonneg (by norm_num) (hBracket k))).mp
      rw [mul_pow, hSq (L⁻¹ • k), hSq k, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        mul_pow]
      have hh := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) h₄ 2) (sq_nonneg ‖k‖)
      linarith
    change |ScalarModel.bracket (L⁻¹ • k) ^ m| ≤ _
    rw [abs_of_nonneg (pow_nonneg (hBracket _) _), ← mul_pow]
    exact pow_le_pow_left₀ (hBracket _) hb' _
  have he : xWeight m (dilate L y) = dilate L (weightedAmp y w) := by
    funext k i
    simp only [xWeight, weightedAmp, Pi.smul_apply, dilate, w, smul_smul, inv_mul_cancel₀ hp.ne',
      one_smul, Complex.real_smul]
    ring
  obtain ⟨hv, hn⟩ := weighted_amplitude_of_X hy hw hb
  refine ⟨?_, ?_⟩
  · change Amplitude (xWeight m (dilate L y))
    rw [he]
    exact dilate_valid hp hv
  · simpa only [xNorm, he, normAmp, dilate_pair hp] using hn

/-- All active scales use the actual native amplitude. Its scalar
energy has every Fourier order with a bound uniform over the active
ratio interval; in particular order seven costs at most `2 * 4^7`. -/
theorem continuation_active_native_fourier (A : Continuation g J) (t R : ℝ) (j : ℕ)
    (hActive : active R j) :
    let z := native R j (A.y t)
    Amplitude z ∧ SmoothEnergy (toEnergy units (scalar z)) ∧
    ∀ m, xNorm m (toEnergy units (scalar z)) ≤ 2 * 4 ^ m * xNorm m (A.y t) := by
  obtain ⟨hAmp, he, hSmooth⟩ := continuation_scalar_reference_fourier A t
  let L := R / r j
  have hL := active_ratio R j hActive
  have hp : 0 < L := lt_of_lt_of_le (by norm_num) hL.1
  let f := toAmp units (A.y t)
  let y := toEnergy units (scalar f)
  change Amplitude (L • dilate L f) ∧
    SmoothEnergy (toEnergy units (scalar (L • dilate L f))) ∧
    ∀ m, xNorm m (toEnergy units (scalar (L • dilate L f))) ≤ 2 * 4^m * xNorm m (A.y t)
  rw [native_scalar_energy f hp]
  refine ⟨real_amplitude_smul L (dilate_valid hp hAmp), ?_, ?_⟩
  · exact fun m => x_smul (Real.sqrt L) (dilate_fourier_bound hL (hSmooth m)).1
  · intro m
    obtain ⟨hDilate, hNorm⟩ := dilate_fourier_bound hL (hSmooth m)
    have hWeight : xWeight m (Real.sqrt L • dilate L y) =
        Real.sqrt L • xWeight m (dilate L y) := by
      funext k
      simp only [xWeight, weightedAmp, Pi.smul_apply, smul_comm (bracket k ^ m) (Real.sqrt L)]
    have hScale : xNorm m (Real.sqrt L • dilate L y) = Real.sqrt L * xNorm m (dilate L y) := by
      change normAmp (xWeight m (Real.sqrt L • dilate L y)) = _
      rw [hWeight]
      change normAmp ((Real.sqrt L : ℂ) • xWeight m (dilate L y)) =
        Real.sqrt L * normAmp (xWeight m (dilate L y))
      have hScaled : Amplitude ((Real.sqrt L : ℂ) • xWeight m (dilate L y)) :=
        amplitude_smul _ hDilate
      rw [← ampLp_norm hScaled, ampLp_smul _ hDilate, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), ampLp_norm hDilate]
    have hs : Real.sqrt L ≤ 2 := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : 0 ≤ (2 : ℝ))).mp
      rw [Real.sq_sqrt hp.le]
      norm_num
      exact hL.2
    calc
      _ = Real.sqrt L * xNorm m (dilate L y) := hScale
      _ ≤ 2 * (4 ^ m * xNorm m y) :=
        mul_le_mul hs hNorm (Real.sqrt_nonneg _) (by norm_num)
      _ = _ := by rw [xNorm_eq_of_ae m he, mul_assoc]

end QG.Scalar.Geometry
