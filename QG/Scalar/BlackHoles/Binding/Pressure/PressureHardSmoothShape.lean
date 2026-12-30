import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardSpinProfiles
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Real shape bumps on the hard recoil fibres, with the same spin Gram law. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Canonical.ReserveFibre
open QG.Scalar.Binding.MovingHardQuotient QG.Scalar.Binding.MovingSpin QG.Scalar.Binding.MovingSpinCover
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Binding.PressureHardSmoothShape

variable {m : ℕ} (c : Constants) (hn : m + 2 = 8 ∨ m + 2 = 9)
  (F : Bands (m + 2)) (q : ℕ) (φ : Shell (m + 2) → ℝ)

def squareMass : ℝ := ∫ y, φ y ^ 2 ∂reference c hn

/-- Any bounded rotation-invariant bump inside the band's support retains
the exact Haar frame law for its squared weight. -/
theorem bump_frame_integral (hφ : Measurable φ) {L : ℝ}
    (hB : ∀ y, ‖φ y‖ ≤ L) (hS : ∀ y ∈ normalizedShapeSpace (m + 2), y ∉ F.sets q → φ y = 0)
    (hR : ∀ (R : VacancyRotation) y, φ (vacancyShellIsometry R.val (m + 2) y) = φ y)
    (g : VacancySO3 → ℂ) (hg : Continuous g) :
    (∫ y, φ y ^ 2 • g (MovingHardQuotient.frame y) ∂reference c hn) =
      squareMass c hn φ • ∫ R, g R ∂vacancySO3Haar := by
  let μ := reference c hn
  let _ := reference_probability c hn
  let w := fun y => ENNReal.ofReal (φ y ^ 2)
  have hw : Measurable w := (hφ.pow_const 2).ennreal_ofReal
  have hB' (y : Shell (m + 2)) : w y ≤ ENNReal.ofReal (L ^ 2) := by
    apply ENNReal.ofReal_le_ofReal
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB y) _
  have hrot (R : VacancyRotation) (y : Shell (m + 2)) :
      w (vacancyShellIsometry R.val (m + 2) y) = w y := by dsimp [w]; rw [hR]
  have hH := band_weighted_haar c hn F q hw ENNReal.ofReal_lt_top hB' hrot
  have hRef : ∀ᵐ y ∂μ, y ∈ normalizedShapeSpace (m + 2) :=
    (reference_support c hn).mono fun _ hy => hy.1
  have hSupport : (F.sets q).indicator (fun y => φ y ^ 2 • g (MovingHardQuotient.frame y)) =ᵐ[μ]
      fun y => φ y ^ 2 • g (MovingHardQuotient.frame y) := by
    filter_upwards [hRef] with y hyN
    by_cases hy : y ∈ F.sets q <;> simp [hy, hS y hyN]
  have hReal : (∫⁻ y in F.sets q, w y ∂μ).toReal = squareMass c hn φ := by
    have hId : (F.sets q).indicator (fun y => φ y ^ 2) =ᵐ[μ] fun y => φ y ^ 2 := by
      filter_upwards [hRef] with y hyN
      by_cases hy : y ∈ F.sets q <;> simp [hy, hS y hyN]
    rw [squareMass, ← integral_congr_ae hId, integral_indicator (F.measurable q)]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (hφ.pow_const 2).aestronglyMeasurable]
  calc
    _ = ∫ y in F.sets q, φ y ^ 2 • g (MovingHardQuotient.frame y) ∂μ := by
      rw [← integral_indicator (F.measurable q), integral_congr_ae hSupport]
    _ = ∫ y, g (MovingHardQuotient.frame y) ∂((μ.withDensity w).restrict (F.sets q)) := by
      rw [restrict_withDensity (F.measurable q), integral_withDensity_eq_integral_toReal_smul hw
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [w, ENNReal.toReal_ofReal (sq_nonneg _)]
    _ = _ := by
      rw [← integral_map_of_stronglyMeasurable (frame_measurable m) hg.stronglyMeasurable, hH,
        integral_smul_measure, hReal]

/-- The physical positive-orientation coefficient with a real smooth
replacement for the shape indicator. -/
def bumpCoefficient (J : ℕ) (i : Weight (2 * J)) (y : Shell (m + 2)) : ℂ :=
  ((Real.sqrt ((2 * (J : ℝ) + 1) / squareMass c hn φ) * φ y : ℝ) : ℂ) *
    descended J (MovingHardQuotient.frame y) i 0

/-- Smooth shape weighting preserves the exact orthogonality across
spin and magnetic indices, with the probability Haar constants. -/
theorem bump_gram (hφ : Measurable φ) {L : ℝ} (hB : ∀ y, ‖φ y‖ ≤ L)
    (hS : ∀ y ∈ normalizedShapeSpace (m + 2), y ∉ F.sets q → φ y = 0)
    (hR : ∀ (R : VacancyRotation) y, φ (vacancyShellIsometry R.val (m + 2) y) = φ y)
    (hMass : 0 < squareMass c hn φ)
    (J K : ℕ) (i : Weight (2 * J)) (k : Weight (2 * K)) :
    (∫ y, conj (bumpCoefficient c hn φ J i y) * bumpCoefficient c hn φ K k y ∂reference c hn) =
      if J = K ∧ i.val = k.val then (1 : ℂ) else 0 := by
  let B (J : ℕ) : ℝ := Real.sqrt ((2 * (J : ℝ) + 1) / squareMass c hn φ)
  let g (R : VacancySO3) := ((B J : ℂ) * B K) *
    (descended K R k 0 * star (descended J R i 0))
  have hg : Continuous g :=
    continuous_const.mul (((continuous_descended K).matrix_elem k 0).mul
      ((continuous_descended J).matrix_elem i 0).star)
  have he (y : Shell (m + 2)) :
      conj (bumpCoefficient c hn φ J i y) * bumpCoefficient c hn φ K k y =
        φ y ^ 2 • g (MovingHardQuotient.frame y) := by
    simp only [bumpCoefficient, B, g, map_mul, Complex.conj_ofReal, Complex.star_def,
      Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_mul]
    ring
  simp_rw [he]
  rw [bump_frame_integral c hn F q φ hφ hB hS hR g hg]
  simp only [g, integral_const_mul, Complex.real_smul]
  by_cases hJK : J = K
  · subst K
    rw [haar_frame_equal]
    by_cases hik : i = k
    · subst k
      have hBmul : ((B J : ℂ) * B J) =
          (2 * (J : ℂ) + 1) / (squareMass c hn φ : ℂ) := by
        dsimp only [B]
        exact_mod_cast (Real.mul_self_sqrt (show 0 ≤ (2 * (J : ℝ) + 1) / squareMass c hn φ by positivity))
      rw [hBmul]
      simp only [and_self, ite_true]
      have hN : (2 * (J : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * J)
      field_simp [Complex.ofReal_ne_zero.mpr hMass.ne', hN]
    · have hval : i.val ≠ k.val := fun e => hik (Fin.ext e)
      simp [Ne.symm hik, hval]
  · rw [haar_frame_ne (Ne.symm hJK)]
    simp [hJK]


/-- The normalized smooth coefficient has the same spin Gram on every
admissible momentum fibre with its literal physical half-density. -/
theorem physical_bump_gram (hφ : Measurable φ) {L : ℝ} (hB : ∀ y, ‖φ y‖ ≤ L)
    (hS : ∀ y ∈ normalizedShapeSpace (m + 2), y ∉ F.sets q → φ y = 0)
    (hR : ∀ (R : VacancyRotation) y, φ (vacancyShellIsometry R.val (m + 2) y) = φ y)
    (hMass : 0 < squareMass c hn φ) (J K : ℕ) (i : Weight (2 * J)) (k : Weight (2 * K))
    (d : ℝ) (p : Space3) (hp : ‖p‖ < d / 100) :
    let P := MovingHardGeometry.densityPatch c (n := m + 1) hn
    let ν := (vacancyMovingFibre c (d, p)).withDensity (fun y => ENNReal.ofReal (P.halfDensity y ^ 2))
    (∫ y, conj (bumpCoefficient c hn φ J i (QG.Canonical.BindingRanges.shape y)) *
      bumpCoefficient c hn φ K k (QG.Canonical.BindingRanges.shape y) ∂ν) =
      if J = K ∧ i.val = k.val then (1 : ℂ) else 0 := by
  dsimp only
  have hm (j : ℕ) (v : Weight (2*j)) : Measurable (bumpCoefficient c hn φ j v) := by
    apply (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hφ)).mul
    exact ((continuous_descended j).matrix_elem v 0).measurable.comp (frame_measurable _)
  have h : StronglyMeasurable (fun y => conj (bumpCoefficient c hn φ J i y) *
      bumpCoefficient c hn φ K k y) :=
    ((Complex.continuous_conj.measurable.comp (hm J i)).mul (hm K k)).stronglyMeasurable
  rw [← integral_map_of_stronglyMeasurable (vacancyShape_measurable _) h,
    (MovingHardGeometry.densityPatch c (n := m + 1) hn).fixedShape d p hp]
  exact bump_gram c hn F q φ hφ hB hS hR hMass J K i k

end QG.Scalar.Binding.PressureHardSmoothShape
