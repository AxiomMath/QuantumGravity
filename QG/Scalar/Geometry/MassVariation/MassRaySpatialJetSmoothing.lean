import QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Transfer ordered spatial derivatives from Banach-valued translation
orbits to the compact smoothing kernel. -/

noncomputable section
open MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem spatialDifferentialWord_append (g : Space3 → E) (l k : List Axis) :
    spatialDifferentialWord g (l ++ k) = spatialDifferentialWord (spatialDifferentialWord g k) l := by
  simp only [spatialDifferentialWord, List.foldr_append]

/-- An ordered word costs one derivative per entry. -/
theorem spatialDifferentialWord_contDiff {g : Space3 → E} (l : List Axis) (n : ℕ)
    (hg : ContDiff ℝ (↑(n + l.length) : ℕ∞ω) g) :
    ContDiff ℝ n (spatialDifferentialWord g l) := by
  induction l generalizing n with
  | nil => simpa using hg
  | cons i l ih =>
    have h : ContDiff ℝ (↑(n + 1) : ℕ∞ω) (spatialDifferentialWord g l) :=
      ih (n + 1) (by rwa [show n + 1 + l.length = n + (i :: l).length by simp only [List.length_cons]; omega])
    exact (h.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

theorem spatialDerivative_hasCompactSupport {f : Function3} (h : HasCompactSupport f)
    (l : List Axis) : HasCompactSupport (spatialDerivative f l) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact ih.fderiv_apply ℝ (axis i)

/-- Bochner integration by parts moves each derivative onto the compact
kernel. The kernel derivatives are in reverse order. -/
theorem integral_smul_spatialDifferentialWord {f : Function3} {g : Space3 → E}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hfc : HasCompactSupport f)
    (l : List Axis) (gSmooth : ContDiff ℝ (↑l.length : ℕ∞ω) g) :
    (∫ x, f x • spatialDifferentialWord g l x) =
      (-1 : ℝ) ^ l.length • ∫ x, spatialDerivative f l.reverse x • g x := by
  induction l generalizing f with
  | nil => simp [spatialDerivative]
  | cons i l ih =>
    let G := spatialDifferentialWord g l
    have hG : ContDiff ℝ (1 : ℕ∞ω) G :=
      spatialDifferentialWord_contDiff l 1 (by simpa [Nat.add_comm] using gSmooth)
    have hG₀ : Continuous G := hG.continuous
    have hg : ContDiff ℝ (↑l.length : ℕ∞ω) g := gSmooth.of_le (by norm_cast; simp)
    have hword : Continuous (spatialDifferentialWord g (i :: l)) :=
      (spatialDifferentialWord_contDiff (i :: l) 0 (by simpa using gSmooth)).continuous
    let D := partialD f i
    have hD (n : ℕ) := partialD_smooth (hf (n + 1)) i
    have hDc : HasCompactSupport D := hfc.fderiv_apply ℝ (axis i)
    have h1 : Integrable (fun x => D x • G x) :=
      ((hD 0).continuous.smul hG₀).integrable_of_hasCompactSupport hDc.smul_right
    have h2 : Integrable (fun x => f x • spatialDirection i G x) :=
      ((hf 0).continuous.smul
        hword).integrable_of_hasCompactSupport
        hfc.smul_right
    have h3 : Integrable (fun x => f x • G x) :=
      ((hf 0).continuous.smul hG₀).integrable_of_hasCompactSupport hfc.smul_right
    have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (v := axis i)
      h1 h2 h3 (fun x _ => (hf 1).differentiable one_ne_zero x)
      (fun x _ => hG.differentiable one_ne_zero x)
    change (∫ x, f x • spatialDirection i G x) = _
    change (∫ x, f x • spatialDirection i G x) = -(∫ x, D x • spatialDifferentialWord g l x) at h
    have he : spatialDerivative f (i :: l).reverse = spatialDerivative D l.reverse := by
      rw [List.reverse_cons]
      exact spatialDifferentialWord_append f l.reverse [i]
    rw [h, ih hD hDc hg, he, List.length_cons, pow_succ, mul_smul, neg_one_smul, smul_neg]

end QG.Scalar.Geometry.Dirichlet
