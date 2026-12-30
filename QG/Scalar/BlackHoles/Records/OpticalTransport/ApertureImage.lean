import QG.ScalarModel.BlackHoles.Flight
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Positive-frequency smooth representatives of aperture images and eigenfunctions. -/

noncomputable section

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven MeasureTheory Set
open scoped FourierTransform

variable {d : Mesh} {R : ℝ}

private theorem fourier_eq_oscillatory (g : Wave) (k : ℝ) :
    𝓕 g (k / (2 * Real.pi)) = ∫ x, cis (-k * x) * g x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    have harg : -2 * Real.pi * x * (k / (2 * Real.pi)) = -k * x := by
      field_simp [Real.pi_ne_zero]
    dsimp only
    rw [harg, smul_eq_mul, cis, mul_comm Complex.I]

private theorem compact_fourier_contDiff {g : Wave} (hi : Integrable g)
    (hg : HasCompactSupport g) (n : ℕ) : ContDiff ℝ n (𝓕 g) := by
  apply Real.contDiff_fourier
  intro j _
  have hc : Continuous (fun x : ℝ => ‖x‖ ^ j) := continuous_norm.pow _
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn hg hc.continuousOn
  refine (hi.norm.const_mul C).mono' (hc.aestronglyMeasurable.mul hi.norm.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
  by_cases hx : x ∈ tsupport g
  · have hbound : ‖x‖ ^ j ≤ C := by
      simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) j)] using hC x hx
    exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero, mul_zero]

private theorem aperture_cut_tsupport (a : Aperture d R) (f : Wave) :
    (tsupport fun k => (a.η k : ℂ) * f k) ⊆ tsupport a.η := by
  apply closure_mono
  intro k hk
  change a.η k ≠ 0
  intro h
  exact hk (by simp [h])

theorem aperture_cut_integrable (a : Aperture d R) {f : Wave} (hf : MemLp f 2 volume) :
    Integrable (fun k => (a.η k : ℂ) * f k) := by
  let g : Wave := fun k => (a.η k : ℂ) * f k
  have hη : Continuous (fun k => (a.η k : ℂ)) :=
    Complex.continuous_ofReal.comp (a.band.1 0).continuous
  have hg₂ : MemLp g 2 volume := by
    refine hf.of_le (hη.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun k => ?_)
    rw [show g k = (a.η k : ℂ) * f k from rfl, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (a.band.2.1 k).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (a.band.2.1 k).2
  have hsupport := (aperture_cut_tsupport a f).trans a.band.2.2.2
  apply memLp_one_iff_integrable.1
  refine hg₂.mono_exponent_of_measure_support_ne_top
    (s := Icc (gap d R / 4) (3 * bandwidth R)) ?_ isCompact_Icc.measure_ne_top one_le_two
  intro k hk
  exact image_eq_zero_of_notMem_tsupport fun h => hk (hsupport h)

/-- The two aperture cutoffs send every square-integrable input to a smooth
function compactly supported at positive frequencies. -/
theorem aperture_positiveBand (a : Aperture d R) (hR : 0 < R) {f : Wave}
    (hf : MemLp f 2 volume) : positiveBand (aperture a f) := by
  let g : Wave := fun k => (a.η k : ℂ) * f k
  let y : Wave := Bplus g
  let I : Set ℝ := Ioc (Lw d R / 2) (6 * Lw d R)
  let z : Wave := I.indicator y
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hinterval : Lw d R / 2 ≤ 6 * Lw d R := by linarith
  have hgi : Integrable g := aperture_cut_integrable a hf
  have hgc : HasCompactSupport g :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      ((aperture_cut_tsupport a f).trans a.band.2.2.2)
  have hy_eq : y = fun x => 𝓕 g (-x / (2 * Real.pi)) / Real.sqrt (2 * Real.pi) := by
    funext x
    simp only [y, Bplus, fourier_eq_oscillatory, neg_neg]
  have hy : Continuous y := by
    rw [hy_eq]
    exact (((compact_fourier_contDiff hgi hgc 0).continuous).comp (by fun_prop)).div_const _
  have hzi : Integrable z :=
    (integrable_indicator_iff measurableSet_Ioc).2 (hy.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hzc : HasCompactSupport z := by
    refine isCompact_Icc.of_isClosed_subset isClosed_closure
      (show tsupport z ⊆ Icc (Lw d R / 2) (6 * Lw d R) from ?_)
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra hn
    exact hx (indicator_of_notMem (fun hi => hn (Ioc_subset_Icc_self hi)) _)
  have hap_eq : aperture a f =
      fun k => (a.η k : ℂ) * (𝓕 z (k / (2 * Real.pi)) / Real.sqrt (2 * Real.pi)) := by
    funext k
    change (a.η k : ℂ) * ((∫ x in Lw d R / 2..6 * Lw d R, cis (-k * x) * y x) /
      Real.sqrt (2 * Real.pi)) = _
    rw [intervalIntegral.integral_of_le hinterval, ← integral_indicator measurableSet_Ioc,
      fourier_eq_oscillatory]
    congr 2
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change I.indicator (fun x => cis (-k * x) * y x) x = cis (-k * x) * I.indicator y x
    by_cases hx : x ∈ I
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, mul_zero]
  have hs : tsupport (aperture a f) ⊆ Icc (gap d R / 4) (3 * bandwidth R) := by
    rw [hap_eq]
    exact (aperture_cut_tsupport a _).trans a.band.2.2.2
  refine ⟨?_, isCompact_Icc.of_isClosed_subset isClosed_closure hs, ?_⟩
  · intro n
    rw [hap_eq]
    exact (Complex.ofRealCLM.contDiff.comp (a.band.1 n)).mul
      (((compact_fourier_contDiff hzi hzc n).comp (contDiff_id.div_const _)).div_const _)
  · intro k hk
    exact (div_pos (div_pos d.positive.2.1 hR) (by norm_num)).trans_le (hs hk).1

theorem aperture_congr_ae (a : Aperture d R) {f g : Wave} (h : f =ᵐ[volume] g) :
    aperture a f = aperture a g := by
  have heq : Bplus (fun k => (a.η k : ℂ) * f k) = Bplus (fun k => (a.η k : ℂ) * g k) := by
    funext x
    unfold Bplus
    congr 1
    apply integral_congr_ae
    filter_upwards [h] with k hk
    rw [hk]
  unfold aperture
  rw [heq]

/-- A nonzero-eigenvalue eigenfunction has a positive-band representative
that satisfies the eigenvalue equation pointwise. -/
theorem aperture_eigen_positiveBand (a : Aperture d R) (hR : 0 < R) {f : Wave}
    (hf : MemLp f 2 volume) {eigenvalue : ℂ} (hne : eigenvalue ≠ 0)
    (heig : aperture a f =ᵐ[volume] eigenvalue • f) :
    ∃ g : Wave, g =ᵐ[volume] f ∧ positiveBand g ∧ aperture a g = eigenvalue • g := by
  let g : Wave := fun x => eigenvalue⁻¹ * aperture a f x
  have hg : g =ᵐ[volume] f := by
    filter_upwards [heig] with x hx
    change aperture a f x = eigenvalue * f x at hx
    change eigenvalue⁻¹ * aperture a f x = f x
    rw [hx, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hb := aperture_positiveBand a hR hf
  have hs : tsupport g ⊆ tsupport (aperture a f) := tsupport_mul_subset_right
  refine ⟨g, hg, ⟨fun n => contDiff_const.mul (hb.1 n),
    hb.2.1.of_isClosed_subset isClosed_closure hs, hs.trans hb.2.2⟩, ?_⟩
  rw [aperture_congr_ae a hg]
  funext x
  change aperture a f x = eigenvalue * (eigenvalue⁻¹ * aperture a f x)
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

end QG.Scalar.Records
