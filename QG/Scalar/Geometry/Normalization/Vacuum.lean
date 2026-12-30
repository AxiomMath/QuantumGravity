import QG.Scalar.Geometry.Dirichlet.StrongBounds
import QG.Boson.LabelDensity
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Vacuum normalization by the actual label cone. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel Canonical Boson

variable {c : Constants} {y : Amp} {R : ℝ} {E : Amp → ℝ} {grad : Amp → Amp}

theorem weighted_amplitude_of_X {m : ℕ} (hy : X m y) {w : Space3 → ℝ}
    (hw : Measurable w) {B : ℝ} (h : ∀ k, |w k| ≤ B * bracket k ^ m) :
    Amplitude (weightedAmp y w) ∧ normAmp (weightedAmp y w) ≤ B * xNorm m y := by
  let v := fun k => w k / bracket k ^ m
  have hv : Measurable v := hw.div (by unfold bracket; fun_prop)
  have hpos (k : Space3) : 0 < bracket k ^ m := by unfold bracket; positivity
  have hvb (k : Space3) : ‖v k‖ ≤ B := by
    dsimp only [v]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos k)]
    exact (div_le_iff₀ (hpos k)).mpr (h k)
  have he : weightedAmp y w = weightedAmp (xWeight m y) v := by
    funext k
    simp only [weightedAmp, xWeight, v, smul_smul, div_mul_cancel₀ _ (hpos k).ne']
  rw [he]
  have hval : Amplitude (weightedAmp (xWeight m y) v) := by
    refine ⟨fun i => ((hy.1 i).norm.const_mul B).mono'
      (hv.aestronglyMeasurable.smul (hy.1 i).aestronglyMeasurable) ?_, ?_⟩
    · filter_upwards with k
      simpa only [weightedAmp, Pi.smul_apply, norm_smul] using
        mul_le_mul_of_nonneg_right (hvb k) (norm_nonneg (xWeight m y k i))
    · filter_upwards [hy.2] with k hk
      simpa only [weightedAmp, Complex.coe_smul] using screen_smul (v k : ℂ) hk
  refine ⟨hval, ?_⟩
  rw [← ampLp_norm hval, xNorm, ← ampLp_norm hy]
  classical
  simp only [ampLp, dite_eq_left hval, dite_eq_left (show Amplitude (xWeight m y) from hy)]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(packFrame_memLp _ hval).coeFn_toLp, (packFrame_memLp _ hy).coeFn_toLp]
    with k hk hk'
  rw [hk, hk']
  change ‖WithLp.toLp 2 (v k • xWeight m y k)‖ ≤ B * ‖WithLp.toLp 2 (xWeight m y k)‖
  rw [WithLp.toLp_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right (hvb k) (norm_nonneg _)

theorem lower_X {m n : ℕ} (h : n ≤ m) (hy : X m y) : X n y ∧ xNorm n y ≤ xNorm m y := by
  have hb (k : Space3) : 1 ≤ bracket k := by
    unfold bracket
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hw (k) : |bracket k ^ n| ≤ 1 * bracket k ^ m := by
    rw [abs_of_nonneg (pow_nonneg (zero_le_one.trans (hb k)) _), one_mul]
    exact pow_le_pow_right₀ (hb k) h
  simpa only [one_mul, X, xNorm, xWeight] using weighted_amplitude_of_X hy (w := fun k => bracket k ^ n)
    (by unfold bracket; fun_prop) hw

theorem toEnergy_X_two (c : Constants) (hy : X 2 y) :
    Amplitude (toEnergy c y) ∧ normAmp (toEnergy c y) ≤ Real.sqrt c.hbar * xNorm 2 y := by
  apply weighted_amplitude_of_X hy (by fun_prop)
  intro k
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul c.quantum.le, bracket,
    Real.sq_sqrt (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [sq_nonneg (‖k‖ - 1), sq_nonneg (‖k‖ ^ 2)]⟩

/-- Vanishing of real first variations on Schwartz energy data already
determines the X₂ gradient, including the low-frequency region. -/
theorem energyData_separates (c : Constants) (hy : X 2 y)
    (h : ∀ z, (pairAmp y (energyData c z)).re = 0) : y =ᵐ[volume] 0 := by
  let f := toEnergy c y
  have hf : Amplitude f := (toEnergy_X_two c hy).1
  have hz (z : Label) : (pairAmp f (amplitude c.hbar z)).re = 0 := by
    rw [← h z]
    apply congrArg Complex.re
    apply integral_congr_ae
    filter_upwards with k
    exact Finset.sum_congr rfl fun i _ => by
      simp [f, energyData, toEnergy, weightedAmp, Complex.real_smul, mul_comm, mul_left_comm]
  have hzero : normAmp f = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (show 0 ≤ normAmp f from Real.sqrt_nonneg _) (Ne.symm hn)
    obtain ⟨z, hs⟩ := label_dense c.quantum hf hp
    have hv := amplitude_valid c.quantum z
    have hlt := (pair_bound hf (amplitude_sub hv hf)).trans_lt
      (mul_lt_mul_of_pos_left hs hp)
    have he : (pairAmp f (amplitude c.hbar z - f)).re = -(normAmp f ^ 2) := by
      rw [sub_eq_add_neg, pair_add_right hv (amplitude_neg hf) hf, ← neg_one_smul ℂ f,
        pair_smul_right, pair_norm_sq hf, Complex.add_re, hz]
      simp [← Complex.ofReal_pow]
    have hab := Complex.abs_re_le_norm (pairAmp f (amplitude c.hbar z - f))
    rw [he, abs_neg, abs_of_nonneg (sq_nonneg _), pow_two] at hab
    exact (lt_irrefl _) (hab.trans_lt hlt)
  filter_upwards [norm_eq_zero_ae hf hzero, Measure.ae_ne (volume : Measure Space3) 0] with k hk hne
  have hpos := Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hne))
  exact (smul_eq_zero.mp (show Real.sqrt (c.hbar * ‖k‖) • y k = 0 from hk)).resolve_left hpos.ne'

/-- Positivity on the weighted Einstein chart forces the strong branch to
have zero gradient at the origin. Only the label slopes there are needed. -/
theorem strongVacuum (hR : 0 < R) (hx : X 2 (grad 0))
    (hag : ∀ z, smallData (QG.Geometry.einsteinChart c).radius z → inBall R (energyData c z) →
      E (energyData c z) = (QG.Geometry.einsteinChart c).energy z)
    (hs : ∀ z, HasDerivAt (fun s : ℝ => E (0 + s • energyData c z))
      (2 * (pairAmp (grad 0) (energyData c z)).re) 0) :
    E 0 = 0 ∧ grad 0 =ᵐ[volume] 0 := by
  let C := QG.Geometry.einsteinChart c
  have hzero : inBall R 0 := ⟨x_zero _, by rwa [xNorm_zero]⟩
  have he : E 0 = 0 := by
    simpa using hag 0 (QG.Geometry.smallData_nhds C.radii.1).self_of_nhds
      (by simpa using hzero)
  refine ⟨he, energyData_separates c hx (fun z => ?_)⟩
  have hmin : IsLocalMin (fun s : ℝ => E (0 + s • energyData c z)) 0 := by
    have hc : Continuous (fun s : ℝ => s • z) := continuous_id.smul continuous_const
    filter_upwards [energy_ray_ball hzero (CarrierLabels.smoothLabels c z 2),
      (hc.tendsto' 0 0 (zero_smul ℝ z)).eventually (QG.Geometry.smallData_nhds C.radii.1)] with t ht hl
    simp only [zero_add, ← energyData_smul] at ht
    simp only [zero_smul, zero_add, he, ← energyData_smul, hag _ hl ht]
    exact (norm_nonneg _).trans (C.positive _ hl).1
  exact (mul_eq_zero.mp (hmin.hasDerivAt_eq_zero (hs z))).resolve_left (by norm_num)

end QG.Scalar.Geometry
