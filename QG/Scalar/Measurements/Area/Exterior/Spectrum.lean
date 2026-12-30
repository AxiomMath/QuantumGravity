import QG.Scalar.Measurements.Area.Exterior.Fourier
import QG.Scalar.BlackHoles.Barriers.RadialWaves.StaticGroundReflection

/-! Amplitude and half-energy of a compact exterior correction. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Area.Exterior

open private norm_cis_sub_cis_le from QG.Scalar.BlackHoles.Barriers.RadialWaves.StaticGroundReflection
open private transform1_of_integrable_continuous from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private slotProjection_norm from QG.Scalar.Measurements.Area.Exterior.Remainder

private def correctionScale : ℝ := 2 / Real.sqrt (2*Real.pi)

/-- The real correction to the amplitude in the measure `dp`. -/
def lineCorrection (odd : Bool) (h : ℝ → ℝ) (p : ℝ) : ℝ :=
  correctionScale * fourierSlot odd h p / Real.sqrt p

private theorem norm_slot_le_fourier (odd : Bool) (h : ℝ → ℝ) (p : ℝ) :
    ‖fourierSlot odd h p‖ ≤ ‖transform1 h p‖ := by
  unfold fourierSlot
  simpa only [Complex.norm_conj] using slotProjection_norm odd (conj (transform1 h p))

private theorem transform1_meanZero_bound {h : ℝ → ℝ} (hI : Integrable h)
    (hMoment : Integrable (fun x => |x| *‖h x‖)) (hZero : (∫ x, h x) = 0)
    {p : ℝ} (hp : 0 ≤ p) :
    ‖transform1 h p‖ ≤ p*((∫ x, |x| *‖h x‖)/Real.sqrt (2*Real.pi)) := by
  let F (x : ℝ) := cis (-p*x) * (h x : ℂ)
  let H (x : ℝ) := (h x : ℂ)
  have hH : Integrable H := Complex.ofRealCLM.integrable_comp hI
  have hF : Integrable F := by
    refine hI.norm.mono' ((by
      unfold F
      have hC : Continuous (fun x : ℝ => cis (-p*x)) := by unfold cis; fun_prop
      exact hC.aestronglyMeasurable.mul hH.aestronglyMeasurable)) (ae_of_all _ fun x => ?_)
    simp [F, QG.Scalar.Barriers.norm_cis]
  have hZ : (∫ x, H x) = 0 := by
    have hC := Complex.ofRealCLM.integral_comp_comm hI
    change (∫ x, H x) = Complex.ofReal (∫ x, h x) at hC
    rw [hC, hZero, Complex.ofReal_zero]
  have hE (x : ℝ) : F x - H x = (cis (-p*x)-1)*(h x : ℂ) := by dsimp [F,H]; ring
  have hB : ‖∫ x, (cis (-p*x)-1)*(h x : ℂ)‖ ≤
      p*(∫ x : ℝ, |x| *‖h x‖) := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hMoment.const_mul p)
    exact ae_of_all _ fun x => by
      have hLip : ‖cis (-p*x)-1‖ ≤ p*|x| := by
        simpa [cis, abs_mul, abs_of_nonneg hp] using norm_cis_sub_cis_le (-p*x) 0
      rw [norm_mul, Complex.norm_real, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hLip (norm_nonneg _)
  rw [transform1_of_integrable hI]
  change ‖(∫ x, F x) / (Real.sqrt (2*Real.pi) : ℂ)‖ ≤ _
  rw [← sub_zero (∫ x, F x), ← hZ, ← integral_sub hF hH]
  simp_rw [hE]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hB (Real.sqrt_nonneg _)

/-- The positive-frequency graph norm of the correction. The first term
is the low-frequency estimate supplied by the zero spatial mean. -/
theorem lineCorrection_weighted_bound (odd : Bool) {h : ℝ → ℝ}
    (hI : Integrable h) (hL : MemLp h 2 volume)
    (hMoment : Integrable (fun x => |x| *‖h x‖)) (hZero : (∫ x, h x) = 0) :
    let G (p : ℝ) := (1+p)*lineCorrection odd h p^2
    let A := (∫ x, |x| *‖h x‖)/Real.sqrt (2*Real.pi)
    IntegrableOn G (Ioi 0) ∧
      (∫ p in Ioi (0 : ℝ), G p) ≤ 2*correctionScale^2*(A^2+∫ x, h x^2) := by
  dsimp only
  let G (p : ℝ) := (1+p)*lineCorrection odd h p^2
  let A := (∫ x, |x| *‖h x‖)/Real.sqrt (2*Real.pi)
  let H (p : ℝ) := ‖transform1 h p‖^2
  let B (p : ℝ) := (Ioc 0 1).indicator (fun _ => 2*correctionScale^2*A^2) p
  obtain ⟨hH,hHEq⟩ := transform1_normSq hI hL
  have hc : 0 ≤ correctionScale := by unfold correctionScale; positivity
  have hFourier : Continuous (transform1 h) := transform1_of_integrable_continuous hI
  have hSlot : Continuous (fourierSlot odd h) := by
    unfold fourierSlot
    exact (slotProjection odd).continuous.comp (Complex.continuous_conj.comp hFourier)
  have hGmeas : Measurable G := by unfold G lineCorrection; fun_prop
  have hBI : Integrable B :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  have hG₀ (p : ℝ) (hp : 0 < p) : 0 ≤ G p := by dsimp [G]; positivity
  have hPoint (p : ℝ) (hp : p ∈ Ioi (0 : ℝ)) :
      ‖G p‖ ≤ B p + 2*correctionScale^2*H p := by
    have hp' : 0 < p := hp
    rw [Real.norm_of_nonneg (hG₀ p hp')]
    have hS : G p = correctionScale^2*((1+p)/p)*fourierSlot odd h p^2 := by
      unfold G lineCorrection
      rw [div_pow, mul_pow, Real.sq_sqrt hp'.le]
      ring
    have hSlotSq : (fourierSlot odd h p)^2 ≤ H p := by
      have h := norm_slot_le_fourier odd h p
      simp only [Real.norm_eq_abs] at h
      have hh := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h
      simpa only [sq_abs, H] using hh
    rw [hS]
    by_cases hp1 : p ≤ 1
    · have hB : B p = 2*correctionScale^2*A^2 := by
        exact indicator_of_mem (show p ∈ Ioc 0 1 from ⟨hp',hp1⟩) _
      have hF : ‖fourierSlot odd h p‖ ≤ p*A :=
        (norm_slot_le_fourier odd h p).trans (transform1_meanZero_bound hI hMoment hZero hp'.le)
      have hSq : (fourierSlot odd h p)^2 ≤ (p*A)^2 := by
        rw [Real.norm_eq_abs] at hF
        have hh := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hF)).mpr hF
        simpa only [sq_abs] using hh
      have hP : (1+p)*p ≤ 2 := by nlinarith [mul_nonneg hp'.le (sub_nonneg.mpr hp1)]
      calc
        _ ≤ correctionScale^2*((1+p)/p)*(p*A)^2 :=
          mul_le_mul_of_nonneg_left hSq (by positivity)
        _ = (1+p)*p*(correctionScale^2*A^2) := by field_simp [hp'.ne']
        _ ≤ B p + 2*correctionScale^2*H p := by
          rw [hB]
          have hS := mul_le_mul_of_nonneg_right hP (show 0 ≤ correctionScale^2*A^2 by positivity)
          have hH₀ : 0 ≤ 2*correctionScale^2*H p := by unfold H; positivity
          linarith only [hS, hH₀]
    · have hRat : (1+p)/p ≤ 2 := (div_le_iff₀ hp').mpr (by linarith [lt_of_not_ge hp1])
      have hB : B p = 0 := indicator_of_notMem (fun h : p ∈ Ioc 0 1 => hp1 h.2) _
      rw [hB, zero_add]
      calc
        _ ≤ correctionScale^2*2*H p := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hRat (sq_nonneg _)) hSlotSq (sq_nonneg _)
            (by positivity)
        _ = _ := by ring
  have hGI : IntegrableOn G (Ioi 0) :=
    ((hBI.add (hH.const_mul (2*correctionScale^2))).integrableOn).mono' hGmeas.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp using hPoint p hp)
  refine ⟨hGI, ?_⟩
  have hBound : (∫ p in Ioi (0 : ℝ), G p) ≤ ∫ p in Ioi (0 : ℝ), B p + 2*correctionScale^2*H p := by
    apply integral_mono_ae hGI (hBI.add (hH.const_mul _)).integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    exact (by simpa only [Real.norm_eq_abs] using le_abs_self (G p) : G p ≤ ‖G p‖).trans (hPoint p hp)
  have hBFin : (∫ p in Ioi (0 : ℝ), B p) ≤ 2*correctionScale^2*A^2 := by
    refine (setIntegral_le_integral hBI (ae_of_all _ fun p => ?_)).trans_eq ?_
    · by_cases h : p ∈ Ioc (0:ℝ) 1 <;> simp [B, h, mul_nonneg, sq_nonneg]
    · unfold B
      rw [integral_indicator measurableSet_Ioc]
      simp [Measure.real]
  have hHFin : (∫ p in Ioi (0 : ℝ), H p) ≤ ∫ x, h x^2 :=
    (setIntegral_le_integral hH (ae_of_all _ fun p => sq_nonneg _)).trans_eq hHEq
  rw [integral_add hBI.integrableOn ((hH.const_mul (2*correctionScale^2)).integrableOn),
    integral_const_mul] at hBound
  calc
    _ ≤ 2*correctionScale^2*A^2 + 2*correctionScale^2*(∫ x, h x^2) :=
      hBound.trans (add_le_add hBFin (mul_le_mul_of_nonneg_left hHFin (by positivity)))
    _ = _ := by ring

end QG.Scalar.Measurements.Area.Exterior
