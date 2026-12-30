import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelRules
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityBounds
import Mathlib.Analysis.Calculus.MeanValue

/-! The density bounds with separate strong smallness and weak amplitude
scales, uniform in the Taylor degree. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory Scattering Geometry.Dirichlet
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm weakNorm_nonneg weakPair_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private remainderCut remainderGrad remainderCut_fderiv strongFree_weakNorm
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private remainder_bounds from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityBounds

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

private abbrev E := ↥freeSpace

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private theorem density_segment_bound {g g' : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hZero : g 0 = 0)
    (hDeriv : ∀ s ∈ Icc 0 1, HasDerivAt g (g' s) s)
    (hBound : ∀ s ∈ Icc 0 1, |g' s| ≤ K) :
    ∀ s ∈ Icc 0 1, |g s| ≤ K := by
  intro s hs
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun q hq => (hDeriv q hq).hasDerivWithinAt)
    (fun q hq => by simpa only [Real.norm_eq_abs] using hBound q hq)
    (left_mem_Icc.mpr zero_le_one) hs
  rw [hZero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1] at h
  exact h.trans (mul_le_of_le_one_right hK hs.2)

/-- The strong scale controls the remainder Hessian. Its
two weak slots and the free energy factor give the weak powers of the
density value and its first two derivatives. -/
theorem high_density_weak (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (N : ℕ) {t d β : ℝ} (z : E),
      0 ≤ β → β ≤ t → ‖z‖ ≤ t → t ≤ r → weakNorm z ≤ d →
      |trialEinsteinDensity c N β z| ≤ C * t * d ^ 4 ∧
      (∀ v, |fderiv ℝ (trialEinsteinDensity c N β) z v| ≤ C * t * d ^ 3 * weakNorm v) ∧
      ∀ v w, |fderiv ℝ (fderiv ℝ (trialEinsteinDensity c N β)) z v w| ≤
        C * t * d ^ 2 * weakNorm v * weakNorm w := by
  obtain ⟨r, B, hr, hB, hR⟩ := remainder_bounds c
  let C := 7 * B + 12
  refine ⟨r, C, hr, by dsimp [C]; positivity, ?_⟩
  intro N t d β z hβ hβt hzt htr hzd
  have ht := hβ.trans hβt
  have hd := (weakNorm_nonneg z).trans hzd
  let R := remainderCut c N
  have hSmooth : ContDiff ℝ ∞ R :=
    contDiff_iff_contDiffAt.mpr fun p => (trialTaylorCutoff_analytic _ _ p).contDiffAt
  obtain ⟨hVal₀, hGrad₀, _⟩ := hR N 0 (by simpa only [norm_zero] using hr.le)
  have hValZero : R 0 = 0 := by
    apply abs_eq_zero.mp
    exact le_antisymm (by simpa [R] using hVal₀) (abs_nonneg _)
  have hGradZero : remainderGrad c N 0 = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa using hGrad₀) (norm_nonneg _)
  have hFirstZero : fderiv ℝ R 0 = 0 := by
    rw [show fderiv ℝ R 0 = _ from remainderCut_fderiv c N 0, hGradZero, map_zero]
  have hRay (s : ℝ) : HasDerivAt (fun q : ℝ => q • z) z s := by
    simpa only [one_smul] using (hasDerivAt_id' s).smul_const z
  have hSecond (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (v w : E) :
      |fderiv ℝ (fderiv ℝ R) (s • z) v w| ≤ B * t * weakNorm v * weakNorm w := by
    have hsNorm : ‖s • z‖ ≤ t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) hs.2).trans hzt
    have hv := weakNorm_nonneg v
    have hw := weakNorm_nonneg w
    exact ((hR N (s • z) (hsNorm.trans htr)).2.2 v w).trans (by gcongr)
  have hFirst (v : E) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      |fderiv ℝ R (s • z) v| ≤ B * t * d * weakNorm v := by
    have hv := weakNorm_nonneg v
    refine density_segment_bound (g := fun q => fderiv ℝ R (q • z) v)
      (g' := fun q => fderiv ℝ (fderiv ℝ R) (q • z) z v)
      (K := B * t * d * weakNorm v) (by positivity)
      (by rw [zero_smul, hFirstZero, zero_apply]) ?_ ?_ s hs
    · intro q _
      exact (newton_variation_hasFDerivAt hSmooth (q • z) v).comp_hasDerivAt q (hRay q)
    · intro q hq
      exact (hSecond q hq z v).trans (by gcongr)
  have hOne : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hValue : |R z| ≤ B * t * d ^ 2 := by
    have h : |R ((1 : ℝ) • z)| ≤ B * t * d * d :=
      density_segment_bound (g := fun q => R (q • z)) (g' := fun q => fderiv ℝ R (q • z) z)
        (K := B * t * d * d) (by positivity) (by rw [zero_smul, hValZero])
        (fun q _ => ((hSmooth.differentiable (by simp) (q • z)).hasFDerivAt).comp_hasDerivAt q (hRay q))
        (fun q hq => (hFirst z q hq).trans (by gcongr)) 1 hOne
    simpa only [one_smul, pow_two, mul_assoc] using h
  have hRFirst (v : E) : |trialWeakPhasePair (remainderGrad c N z) v| ≤ B * t * d * weakNorm v := by
    rw [← remainderCut_fderiv c N z]
    simpa only [R, one_smul] using hFirst v 1 hOne
  have hRSecond (v w : E) : |fderiv ℝ (fderiv ℝ R) z v w| ≤ B * t * weakNorm v * weakNorm w := by
    simpa only [one_smul] using hSecond 1 hOne v w
  have hFree₀ : 0 ≤ strongFree z := by rw [strongFree_weakNorm]; positivity
  have hFree : strongFree z ≤ d ^ 2 := by
    rw [strongFree_weakNorm]
    exact pow_le_pow_left₀ (weakNorm_nonneg z) hzd _
  have hPair (v : E) : |trialWeakPhasePair z v| ≤ 2 * (d * weakNorm v) := by
    have hv := weakNorm_nonneg v
    exact (weakPair_abs z v).trans (by gcongr)
  have hSum (b : ℝ) (hb : 0 ≤ b) : |R z + (b * β) * strongFree z| ≤ (B + b) * t * d ^ 2 := by
    calc
      _ ≤ |R z| + |(b * β) * strongFree z| := abs_add_le _ _
      _ = |R z| + (b * β) * strongFree z := by rw [abs_of_nonneg (mul_nonneg (mul_nonneg hb hβ) hFree₀)]
      _ ≤ B * t * d ^ 2 + (b * t) * d ^ 2 := by gcongr
      _ = _ := by ring
  have hSumOne : |R z + β * strongFree z| ≤ (B + 1) * t * d ^ 2 := by
    simpa only [one_mul] using hSum 1 zero_le_one
  have hSumTwo := hSum 2 (by norm_num)
  have mulBound {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (ha' : a ≤ a') (hb' : b ≤ b') : a * b ≤ a' * b' :=
    mul_le_mul ha' hb' hb (ha.trans ha')
  refine ⟨?_, ?_, ?_⟩
  · change |strongFree z * (R z + β * strongFree z)| ≤ _
    rw [abs_mul, abs_of_nonneg hFree₀]
    calc
      _ ≤ d ^ 2 * ((B + 1) * t * d ^ 2) := by gcongr
      _ = (B + 1) * t * d ^ 4 := by ring
      _ ≤ C * t * d ^ 4 := by gcongr; dsimp [C]; linarith only [hB]
  · intro v
    have hv := weakNorm_nonneg v
    simp only [(trialEinsteinDensity_hasFDerivAt c N β z).fderiv, trialEinsteinDensityGradient,
      map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    change |strongFree z * trialWeakPhasePair (remainderGrad c N z) v +
      (R z + (2 * β) * strongFree z) * trialWeakPhasePair z v| ≤ _
    calc
      _ ≤ strongFree z * |trialWeakPhasePair (remainderGrad c N z) v| +
          |R z + (2 * β) * strongFree z| * |trialWeakPhasePair z v| := by
        simpa only [abs_mul, abs_of_nonneg hFree₀] using abs_add_le
          (strongFree z * trialWeakPhasePair (remainderGrad c N z) v)
          ((R z + (2 * β) * strongFree z) * trialWeakPhasePair z v)
      _ ≤ d ^ 2 * (B * t * d * weakNorm v) +
          ((B + 2) * t * d ^ 2) * (2 * (d * weakNorm v)) :=
        add_le_add (mulBound hFree₀ (abs_nonneg _) hFree (hRFirst v))
          (mulBound (abs_nonneg _) (abs_nonneg _) hSumTwo (hPair v))
      _ = (3 * B + 4) * t * d ^ 3 * weakNorm v := by ring
      _ ≤ C * t * d ^ 3 * weakNorm v := by gcongr; dsimp [C]; linarith only [hB]
  · intro v w
    have hv := weakNorm_nonneg v
    have hw := weakNorm_nonneg w
    have hfive (a b c d e : ℝ) :
        |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
      linarith only [abs_add_le (a + b + c + d) e, abs_add_le (a + b + c) d,
        abs_add_le (a + b) c, abs_add_le a b]
    rw [trialEinsteinDensity_hessian]
    change |strongFree z * fderiv ℝ (fderiv ℝ R) z v w +
      trialWeakPhasePair z v * trialWeakPhasePair (remainderGrad c N z) w +
      trialWeakPhasePair z w * trialWeakPhasePair (remainderGrad c N z) v +
      (R z + (2 * β) * strongFree z) * trialWeakPhasePair v w +
      (2 * β) * (trialWeakPhasePair z v * trialWeakPhasePair z w)| ≤ _
    calc
      _ ≤ strongFree z * |fderiv ℝ (fderiv ℝ R) z v w| +
          |trialWeakPhasePair z v| * |trialWeakPhasePair (remainderGrad c N z) w| +
          |trialWeakPhasePair z w| * |trialWeakPhasePair (remainderGrad c N z) v| +
          |R z + (2 * β) * strongFree z| * |trialWeakPhasePair v w| +
          (2 * β) * (|trialWeakPhasePair z v| * |trialWeakPhasePair z w|) := by
        simpa only [abs_mul, abs_of_nonneg hFree₀, abs_of_nonneg (show 0 ≤ 2 * β by positivity)] using
          hfive (strongFree z * fderiv ℝ (fderiv ℝ R) z v w)
            (trialWeakPhasePair z v * trialWeakPhasePair (remainderGrad c N z) w)
            (trialWeakPhasePair z w * trialWeakPhasePair (remainderGrad c N z) v)
            ((R z + (2 * β) * strongFree z) * trialWeakPhasePair v w)
            ((2 * β) * (trialWeakPhasePair z v * trialWeakPhasePair z w))
      _ ≤ d ^ 2 * (B * t * weakNorm v * weakNorm w) +
          (2 * (d * weakNorm v)) * (B * t * d * weakNorm w) +
          (2 * (d * weakNorm w)) * (B * t * d * weakNorm v) +
          ((B + 2) * t * d ^ 2) * (2 * (weakNorm v * weakNorm w)) +
          (2 * t) * ((2 * (d * weakNorm v)) * (2 * (d * weakNorm w))) :=
        add_le_add
          (add_le_add (add_le_add (add_le_add (mulBound hFree₀ (abs_nonneg _) hFree (hRSecond v w))
            (mulBound (abs_nonneg _) (abs_nonneg _) (hPair v) (hRFirst w)))
            (mulBound (abs_nonneg _) (abs_nonneg _) (hPair w) (hRFirst v)))
            (mulBound (abs_nonneg _) (abs_nonneg _) hSumTwo (weakPair_abs v w)))
          (mulBound (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hβt (by norm_num))
            (mulBound (abs_nonneg _) (abs_nonneg _) (hPair v) (hPair w)))
      _ = C * t * d ^ 2 * weakNorm v * weakNorm w := by dsimp only [C]; ring

end QG.Scalar.Fields
