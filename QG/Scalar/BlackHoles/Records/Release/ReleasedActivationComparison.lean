import QG.Scalar.BlackHoles.Records.Release.ReleasedLineUnitary
import QG.Scalar.BlackHoles.Records.Release.ReleasedPositiveCut

/-! An uncut comparison at the original activation date gives a
comparison after the native positive projection and dating to load. -/

noncomputable section

open Filter MeasureTheory Set QG.Recognition QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH hiding LineFibre bandProject blockVector
open QG.Canonical.BH QG.Canonical.BH.Driven QG.ScalarModel.BH.Driven
open scoped Classical ComplexConjugate ENNReal SchwartzMap

namespace QG.Scalar.Records

open private releaseAdvancePhase releaseAdvancePhase_norm releaseAdvancePhase_borel
  releaseAdvance_bounded from QG.Scalar.BlackHoles.Records.Release.ReleasedTranslatedProfile

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)

theorem releaseAdvance_norm (j : ℕ) (t : ℝ) (v : (B.clock.H j).E) :
    ‖releaseAdvance B j t v‖ = ‖v‖ := by
  let φ := releaseAdvancePhase B j t
  have hUnit : star φ * φ = 1 := by
    funext p
    simp only [Pi.mul_apply, Pi.star_apply, Complex.star_def, Complex.conj_mul', Pi.one_apply,
      show ‖φ p‖ = 1 from releaseAdvancePhase_norm B j t p, one_pow, Complex.ofReal_one]
  rw [releaseAdvance_bounded]
  exact (QG.Spectral.unitaryPhase _ (releaseAdvancePhase_borel B j t) hUnit).norm_map v

def releaseRegularActivationRow (A : Occupation B) (i : Bool) (R : ℝ) (h : A.first ≤ R)
    (j : ℕ) (z : Letters.E) : (B.clock.H j).E :=
  (B.clock.join j).left.pull (bandProject B.clock.data j)
    (blockVector B.clock j (IdleLaw.actualAt A i h (startTime B R) z))

/-- The squared error at load is bounded by the squared error for the
regular activation row and the squared position tail of the uncut
comparison, each with factor two. -/
theorem release_activation_comparison_sq_le (A : Occupation B) (i : Bool) (R : ℝ)
    (h : A.first ≤ R) (j : ℕ) (z : Letters.E) (v : (B.clock.H j).E)
    (g : ℝ → x.H.E) (hg : LineFibre B.clock j v g) :
    let t := loadTime R - startTime B R
    ENNReal.ofReal (‖releaseAdvance B j t (releaseActivationRow B A i R h j z) -
      releaseAdvance B j t v‖ ^ 2) ≤
        2 * ENNReal.ofReal (‖releaseRegularActivationRow B A i R h j z - v‖ ^ 2) +
        2 * (∫⁻ q in Iic (3 * Δ B.clock.s j), ENNReal.ofReal (‖g q‖ ^ 2)) := by
  intro t
  let P := (B.clock.join j).right.pull (B.clock.line.X.P (Ioi (3 * Δ B.clock.s j)))
  let y := releaseRegularActivationRow B A i R h j z
  have hP : ‖P (y - v)‖ ≤ ‖y - v‖ := by
    simpa only [one_mul] using P.le_of_opNorm_le (release_positive_projection_norm_le B.clock j _) _
  have hTri := norm_sub_le_norm_sub_add_norm_sub (P y) (P v) v
  rw [← map_sub] at hTri
  have hBound : ‖P y - v‖ ^ 2 ≤ 2 * ‖y - v‖ ^ 2 + 2 * ‖P v - v‖ ^ 2 := by
    have hs := pow_le_pow_left₀ (norm_nonneg _)
      (hTri.trans (add_le_add hP le_rfl)) 2
    nlinarith only [hs, sq_nonneg (‖y - v‖ - ‖P v - v‖)]
  have hCut := release_positive_projection_error B j (3 * Δ B.clock.s j) hg
  change ENNReal.ofReal (‖releaseAdvance B j t (P y) - releaseAdvance B j t v‖ ^ 2) ≤ _
  rw [← map_sub, releaseAdvance_norm, ← hCut]
  refine (ENNReal.ofReal_le_ofReal hBound).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
  norm_num
  rfl

/-- The activation estimate transfers to the canonical load date with
uniform rapid squared error over all supplied active profiles. The
comparison family is smooth and whole-line at activation. -/
theorem release_activation_comparison_eventually (A : Occupation B) (i : Bool) (m : ℕ) :
    ∃ S : Finset (ℕ × ℕ), ∀ᶠ R : ℝ in atTop, ∀ (h : A.first ≤ R) (z : Letters.E),
      ∀ {ι : Type} (j : ι → ℕ) (d : ι → ℝ) (g : ι → 𝓢(ℝ, x.H.E))
        (v : ∀ a, (B.clock.H (j a)).E),
        (∀ a, active R (j a)) → (∀ a, d a ≤ r (j a) * B.clock.s.h (j a) / 4) →
        (∀ a, LineFibre B.clock (j a) (v a)
          (fun q => g a (q - clockSpeed B.clock.s (j a) * (startTime B R - d a)))) →
        (∑' a, ENNReal.ofReal (((S.sup (schwartzSeminormFamily ℂ ℝ x.H.E)) (g a)) ^ 2)) ≤
          ENNReal.ofReal (Real.sqrt R) →
        (∑' a, ENNReal.ofReal (‖releaseRegularActivationRow B A i R h (j a) z - v a‖ ^ 2)) ≤
          ENNReal.ofReal ((R ^ (m + 1))⁻¹) →
        let t := loadTime R - startTime B R
        (∑' a, ENNReal.ofReal
          (‖releaseAdvance B (j a) t (releaseActivationRow B A i R h (j a) z) -
            releaseAdvance B (j a) t (v a)‖ ^ 2)) ≤ ENNReal.ofReal ((R ^ m)⁻¹) := by
  obtain ⟨S, hS⟩ := release_activation_omitted_sum_eventually B (m + 1)
  refine ⟨S, ?_⟩
  filter_upwards [hS, eventually_ge_atTop (4 : ℝ)] with R hR hFour
  intro h z ι j d g v hActive hDelay hFibre hBudget hClose t
  let err (a : ι) := ENNReal.ofReal (‖releaseRegularActivationRow B A i R h (j a) z - v a‖ ^ 2)
  let tail (a : ι) := ∫⁻ q in Iic (3 * Δ B.clock.s (j a)),
    ENNReal.ofReal (‖g a (q - clockSpeed B.clock.s (j a) * (startTime B R - d a))‖ ^ 2)
  let budget := ENNReal.ofReal ((R ^ (m + 1))⁻¹)
  have hTail : (∑' a, tail a) ≤ budget := hR j d g hActive hDelay hBudget
  calc
    _ ≤ tsum (fun a => 2 * err a + 2 * tail a) := ENNReal.tsum_le_tsum fun a =>
      release_activation_comparison_sq_le B A i R h (j a) z (v a) _ (hFibre a)
    _ = 2 * (∑' a, err a) + 2 * (∑' a, tail a) := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ 2 * budget + 2 * budget := by gcongr
    _ ≤ _ := by
      have hPos : 0 < R := (by norm_num : (0 : ℝ) < 4).trans_le hFour
      have hC : (4 : ℝ) * (R ^ (m + 1))⁻¹ ≤ (R ^ m)⁻¹ := by
        rw [pow_succ, mul_inv, ← mul_assoc, mul_comm (4 : ℝ), mul_assoc]
        exact (mul_le_mul_of_nonneg_left
          (by simpa only [mul_inv_cancel₀ hPos.ne'] using
            mul_le_mul_of_nonneg_right hFour (inv_nonneg.mpr hPos.le))
          (by positivity)).trans_eq (mul_one _)
      change 2 * ENNReal.ofReal ((R ^ (m + 1))⁻¹) +
        2 * ENNReal.ofReal ((R ^ (m + 1))⁻¹) ≤ _
      rw [← add_mul, show (2 : ℝ≥0∞) + 2 = 4 by norm_num, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hC

end QG.Scalar.Records
