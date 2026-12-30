import QG.Boson.Boost.Jacobian
import QG.Boson.Boost.Fibre
import QG.Boson.Sectors
import Mathlib.MeasureTheory.Function.L2Space

/-! The one-particle boost on Lebesgue classes, with the inverse Jacobian to the half power
as in Volume I. -/

noncomputable section
open QG.ScalarModel MeasureTheory
open scoped ComplexConjugate ENNReal
namespace QG.Boson

private def boostFactor (A : Lorentz) (k : Space3) : ℝ :=
  Real.sqrt (‖momentumMap (inverseBoost A) k‖ / ‖k‖)

private theorem transform_at (A : Lorentz) (f : Amp) (k : Space3) :
    transformAmp A f k = fun a =>
      (boostFactor A k : ℂ) *
        transportFibre A (momentumMap (inverseBoost A) k) (f (momentumMap (inverseBoost A) k)) a := by
  funext a
  rcases a with ⟨i, j⟩ | ⟨⟩
  · change transformAmp A f k (tt i j) =
      (boostFactor A k : ℂ) *
        transportFibre A (momentumMap (inverseBoost A) k) (f (momentumMap (inverseBoost A) k))
          (tt i j)
    rw [transportFibre_tt]
    rfl
  · rfl

private theorem transform_forward (A : Lorentz) (f : Amp) (k : Space3) :
    transformAmp A f (momentumMap A k) = fun a =>
      (Real.sqrt (‖k‖ / ‖momentumMap A k‖) : ℂ) * transportFibre A k (f k) a := by
  rw [transform_at]
  simp only [boostFactor, momentum_inverse]

private theorem transform_component_measurable (A : Lorentz) {f : Amp}
    (hf : Amplitude f) (a : Component) :
    AEStronglyMeasurable (fun k => transformAmp A f k a) volume := by
  have hb : Measurable (boostFactor A) :=
    Real.continuous_sqrt.measurable.comp
      ((continuous_norm.comp (continuous_momentumMap (inverseBoost A))).measurable.div
        continuous_norm.measurable)
  have hc : ∀ b : Component, AEStronglyMeasurable
      (fun k => f (momentumMap (inverseBoost A) k) b) volume := fun b =>
    (hf.1 b).aestronglyMeasurable.comp_quasiMeasurePreserving
      (momentum_quasiMeasurePreserving (inverseBoost A))
  have hM (r i : Axis) :
      Measurable (fun k : Space3 => screenMap A (momentumMap (inverseBoost A) k) r i) :=
    (measurable_screenMap A r i).comp (continuous_momentumMap (inverseBoost A)).measurable
  have hcoef (r s i j : Axis) :
      AEStronglyMeasurable (fun k : Space3 =>
        (screenMap A (momentumMap (inverseBoost A) k) r i *
          screenMap A (momentumMap (inverseBoost A) k) s j : ℝ) •
          f (momentumMap (inverseBoost A) k) (tt r s)) volume :=
    ((hM r i).mul (hM s j)).aestronglyMeasurable.smul (hc (tt r s))
  simp_rw [transform_at]
  apply hb.aestronglyMeasurable.smul
  rcases a with ⟨i, j⟩ | ⟨⟩
  · change AEStronglyMeasurable (fun k =>
      transportFibre A (momentumMap (inverseBoost A) k) (f (momentumMap (inverseBoost A) k))
        (tt i j)) volume
    simp_rw [transportFibre_tt, ← Complex.real_smul]
    exact Finset.aestronglyMeasurable_fun_sum _ fun r _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun s _ => hcoef r s i j
  · exact hc sc

private theorem inverseBoost_inverseBoost (A : Lorentz) : inverseBoost (inverseBoost A) = A := by
  cases A
  rfl

private theorem transform_screen (A : Lorentz) {f : Amp} (hf : Amplitude f) :
    ∀ᵐ k ∂volume, Screen k (transformAmp A f k) := by
  have h₁ := (momentum_quasiMeasurePreserving (inverseBoost A)).ae hf.2
  filter_upwards [h₁, ae_momentum_ne_zero] with k hsk hk
  rw [transform_at]
  have hs := transportFibre_screen A (momentum_ne_zero (inverseBoost A) hk) hsk
  rw [momentum_inverse_right] at hs
  exact screen_smul _ hs

private theorem pairFibre_scale_real (c : ℝ) (v w : Fibre) :
    pairFibre (fun a => (c : ℂ) * v a) (fun a => (c : ℂ) * w a) =
      ((c ^ 2 : ℝ) : ℂ) * pairFibre v w := by
  simp only [pairFibre, Finset.mul_sum, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun a _ => by ring

def fibreNormSq (v : Fibre) : ℝ := ∑ a, ‖v a‖ ^ 2

theorem pairFibre_self_re (v : Fibre) : (pairFibre v v).re = fibreNormSq v := by
  simp only [pairFibre, fibreNormSq]
  change (Complex.reCLM (∑ a, conj (v a) * v a)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Complex.normSq_eq_conj_mul_self]
  exact Complex.normSq_eq_norm_sq _

private theorem transform_forward_pair (A : Lorentz) {f g : Amp} {k : Space3}
    (hk : k ≠ 0) (hg : Screen k (g k)) :
    pairFibre (transformAmp A f (momentumMap A k)) (transformAmp A g (momentumMap A k)) =
      (‖k‖ / ‖momentumMap A k‖) • pairFibre (f k) (g k) := by
  rw [transform_forward, transform_forward, pairFibre_scale_real, Real.sq_sqrt (by positivity),
    transportFibre_pair A hk hg, Complex.real_smul]

private theorem transform_normSq (A : Lorentz) {f : Amp} {k : Space3} (hk : k ≠ 0)
    (hf : Screen (momentumMap (inverseBoost A) k) (f (momentumMap (inverseBoost A) k))) :
    fibreNormSq (transformAmp A f k) =
      (‖momentumMap (inverseBoost A) k‖ / ‖k‖) *
        fibreNormSq (f (momentumMap (inverseBoost A) k)) := by
  have h := transform_forward_pair A (f := f) (momentum_ne_zero (inverseBoost A) hk) hf
  rw [momentum_inverse_right] at h
  rw [← pairFibre_self_re, ← pairFibre_self_re, h, Complex.real_smul, Complex.mul_re]
  simp

theorem integrable_fibreNormSq {f : Amp} (hf : Amplitude f) :
    Integrable (fun k => fibreNormSq (f k)) volume := by
  unfold fibreNormSq
  exact integrable_finsetSum _ fun a _ =>
    (memLp_two_iff_integrable_sq_norm (hf.1 a).aestronglyMeasurable).mp (hf.1 a)

private theorem weighted_normSq_integrable (A : Lorentz) {f : Amp} (hf : Amplitude f) :
    Integrable (fun k => (‖momentumMap (inverseBoost A) k‖ / ‖k‖) *
        fibreNormSq (f (momentumMap (inverseBoost A) k))) volume := by
  let g : Space3 → ℝ := fun k => (‖momentumMap (inverseBoost A) k‖ / ‖k‖) *
    fibreNormSq (f (momentumMap (inverseBoost A) k))
  refine (integrable_momentum_substitution_iff A g).mpr ?_
  refine (integrable_fibreNormSq hf).congr ?_
  filter_upwards [ae_momentum_ne_zero] with k hk
  dsimp only [g]
  rw [momentum_inverse]
  field_simp [norm_ne_zero_iff.mpr hk, norm_ne_zero_iff.mpr (momentum_ne_zero A hk)]

theorem transform_valid (A : Lorentz) {f : Amp} (hf : Amplitude f) :
    Amplitude (transformAmp A f) := by
  refine ⟨fun a => ?_, transform_screen A hf⟩
  have hmeas := transform_component_measurable A hf a
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hweighted := weighted_normSq_integrable A hf
  have hnorm : Integrable (fun k => fibreNormSq (transformAmp A f k)) volume := by
    refine hweighted.congr ?_
    filter_upwards [(momentum_quasiMeasurePreserving (inverseBoost A)).ae hf.2,
      ae_momentum_ne_zero] with k hsk hk
    exact (transform_normSq A hk hsk).symm
  refine hnorm.mono' (hmeas.norm.pow 2) ?_
  filter_upwards with k
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (fun b _ => sq_nonneg ‖transformAmp A f k b‖) (Finset.mem_univ a)

theorem transform_pair (A : Lorentz) {f g : Amp} (_hf : Amplitude f) (hg : Amplitude g) :
    pairAmp (transformAmp A f) (transformAmp A g) = pairAmp f g := by
  change (∫ k, pairFibre (transformAmp A f k) (transformAmp A g k)) =
    ∫ k, pairFibre (f k) (g k)
  rw [integral_momentum_substitution A]
  apply integral_congr_ae
  filter_upwards [hg.2, ae_momentum_ne_zero] with k hsk hk
  rw [transform_forward_pair A hk hsk, smul_smul]
  have hscalar : ‖momentumMap A k‖ / ‖k‖ * (‖k‖ / ‖momentumMap A k‖) = 1 := by
    field_simp [norm_ne_zero_iff.mpr hk, norm_ne_zero_iff.mpr (momentum_ne_zero A hk)]
  rw [hscalar, one_smul]

theorem transform_inverse (A : Lorentz) {f : Amp} (hf : Amplitude f) :
    transformAmp (inverseBoost A) (transformAmp A f) =ᵐ[volume] f := by
  filter_upwards [hf.2, ae_momentum_ne_zero] with k hsk hk
  have h := transform_forward (inverseBoost A) (transformAmp A f) (momentumMap A k)
  rw [momentum_inverse, transform_forward] at h
  rw [h, transportFibre_smul, transportFibre_inverse A hk hsk]
  funext a
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
  have hscalar : ‖momentumMap A k‖ / ‖k‖ * (‖k‖ / ‖momentumMap A k‖) = 1 := by
    field_simp [norm_ne_zero_iff.mpr hk, norm_ne_zero_iff.mpr (momentum_ne_zero A hk)]
  rw [hscalar, Real.sqrt_one, Complex.ofReal_one, one_mul]

theorem transform_onto (A : Lorentz) {g : Amp} (hg : Amplitude g) :
    ∃ f, Amplitude f ∧ transformAmp A f =ᵐ[volume] g := by
  refine ⟨transformAmp (inverseBoost A) g, transform_valid (inverseBoost A) hg, ?_⟩
  simpa only [inverseBoost_inverseBoost] using transform_inverse (inverseBoost A) hg

theorem transform_multiplier (A : Lorentz) (d : Space3 → ℂ) (f : Amp) (k : Space3) :
    transformAmp A (fun p a => d p * f p a) k =
      fun a => d (momentumMap (inverseBoost A) k) * transformAmp A f k a := by
  rw [transform_at, transportFibre_smul, transform_at A f]
  funext i
  exact mul_left_comm _ _ _

theorem transform_compose (A B : Lorentz) (f : Amp) :
    transformAmp A (transformAmp B f) =ᵐ[volume] transformAmp (composeBoost A B) f := by
  filter_upwards [ae_momentum_ne_zero] with p hp
  let k := momentumMap (inverseBoost (composeBoost A B)) p
  have hk : k ≠ 0 := momentum_ne_zero _ hp
  have he : momentumMap (composeBoost A B) k = p := momentum_inverse_right _ _
  rw [← he, transform_forward (composeBoost A B), momentum_compose, transform_forward,
    transform_forward, transportFibre_smul, transportFibre_compose A B hk]
  have hscale : ‖momentumMap B k‖ / ‖momentumMap A (momentumMap B k)‖ *
      (‖k‖ / ‖momentumMap B k‖) = ‖k‖ / ‖momentumMap A (momentumMap B k)‖ := by
    rw [mul_comm, div_mul_div_cancel₀ (norm_ne_zero_iff.mpr (momentum_ne_zero B hk))]
  funext i
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), hscale]

end QG.Boson
