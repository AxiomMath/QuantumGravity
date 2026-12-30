import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPacketProfile
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningWindowLeakage

/-! Uniform spatial tail estimates on the literal outgoing packet. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical FourierTransform SchwartzMap ContDiff

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}

open private powerBplus_eq_fourier from QG.Scalar.BlackHoles.Records.Histories.PoweredInteriorPower
open private packet_gap from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPacketProfile
open private opticalBplus_memLp from QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport

private theorem fourierEnvelopeMoment_integrable {b : Wave} (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) (N : ℕ) :
    Integrable (fun y : ℝ => ‖y‖ ^ N * ‖Bplus b y‖ ^ 2) := by
  let f : 𝓢(ℝ, ℂ) := hbc.toSchwartzMap hb
  let g : 𝓢(ℝ, ℂ) := 𝓕 f
  have hg (x : ℝ) : g x = 𝓕 b x := by
    change (𝓕 f : 𝓢(ℝ, ℂ)) x = _
    rw [SchwartzMap.fourier_coe]
    rfl
  let A := SchwartzMap.seminorm ℝ 0 0 g
  have hm : Integrable (fun x : ℝ => ‖x‖ ^ N * ‖g x‖ ^ 2) := by
    apply ((g.integrable_pow_mul volume N).const_mul A).mono' (by fun_prop)
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _))]
    nlinarith [mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ g x)
      (mul_nonneg (pow_nonneg (norm_nonneg x) N) (norm_nonneg (g x)))]
  let k := - (2 * Real.pi)
  have hk : k ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hc := ((integrable_comp_mul_left_iff _ (inv_ne_zero hk)).mpr hm).const_mul
    (‖k‖ ^ N / (Real.sqrt (2 * Real.pi)) ^ 2)
  convert hc using 1
  ext y
  have harg : -y / (2 * Real.pi) = k⁻¹ * y := by
    dsimp only [k]
    rw [inv_neg, neg_mul, div_eq_mul_inv]
    ring
  rw [powerBplus_eq_fourier]
  simp only [harg, ← hg, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [norm_mul, mul_pow, norm_inv]
  have hsc : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne'
  field_simp [hsc, hs]
  have hone : ‖k‖ ^ N * (1 / ‖k‖) ^ N = 1 := by
    rw [← mul_pow, mul_one_div_cancel hsc, one_pow]
  rw [mul_assoc, hone, mul_one]

/-- The spatial tails of a route's exact packet about its moving center
use one finite profile moment for all dates and ports. -/
theorem packet_spatial_tail_le (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ)
    (N : ℕ) {r : ℝ} (hr : 0 < r) :
    let z₀ := Lw d R + (q - portTime t u)
    let B := ∫ y : ℝ, ‖y‖ ^ N * ‖Bplus (fun a => (L.packet a : ℂ)) y‖ ^ 2
    (∫ z in {z : ℝ | r ≤ |z - z₀|}, ‖Bplus (packet L u q) z‖ ^ 2) ≤
      B / (gap d R * r) ^ N := by
  dsimp only
  let G := gap d R
  let z₀ := Lw d R + (q - portTime t u)
  let b : Wave := fun a => L.packet a
  let F := fun y => ‖y‖ ^ N * ‖Bplus b y‖ ^ 2
  let B := ∫ y, F y
  have hG : 0 < G := packet_gap hR
  have hb : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr L.shape.1.1)
  have hbc : HasCompactSupport b := by
    refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset isClosed_closure ?_
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have hp : x ∈ tsupport L.packet := subset_tsupport _ fun h => hx (by simp [b, h])
    exact Ioo_subset_Icc_self (L.shape.1.2.2.2 hp)
  have hF : Integrable F := fourierEnvelopeMoment_integrable hb hbc N
  have hgm : Integrable (fun z : ℝ => F (G * z)) :=
    (integrable_comp_mul_left_iff _ hG.ne').mpr hF
  have hzm : Integrable (fun z : ℝ => F (G * (z - z₀))) := by
    let h := measurePreserving_add_right (volume : Measure ℝ) (-z₀)
    simpa only [sub_eq_add_neg, Function.comp_def] using h.integrable_comp_of_integrable hgm
  have hac : (∫ z : ℝ, F (G * (z - z₀))) = G⁻¹ * B := by
    have htranslate : (∫ z : ℝ, F (G * (z - z₀))) = ∫ z : ℝ, F (G * z) := by
      simpa only [sub_eq_add_neg] using integral_add_right_eq_self (fun z => F (G * z)) (-z₀)
    rw [htranslate, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hG), smul_eq_mul]
  have hpt (z : ℝ) : ‖Bplus (packet L u q) z‖ ^ 2 = G * ‖Bplus b (G * (z - z₀))‖ ^ 2 := by
    rw [packet_Bplus L hR u q, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Real.sqrt_nonneg _), cis, Complex.norm_exp_I_mul_ofReal, mul_one, mul_pow, Real.sq_sqrt hG.le]
    exact congrArg (fun w : ℝ => G * ‖Bplus b w‖ ^ 2)
      (show gap d R * (z - Lw d R - (q - portTime t u)) = G * (z - z₀) by
        dsimp only [z₀, G]
        ring)
  let s := {z : ℝ | r ≤ |z - z₀|}
  have hs : MeasurableSet s := isClosed_le continuous_const (continuous_id.sub continuous_const).abs
    |>.measurableSet
  have hp : 0 < (G * r) ^ N := pow_pos (mul_pos hG hr) _
  have hbound : s.indicator (fun z => ‖Bplus (packet L u q) z‖ ^ 2) ≤
      fun z => (G / (G * r) ^ N) * F (G * (z - z₀)) := by
    intro z
    by_cases hz : z ∈ s
    · rw [indicator_of_mem hz, hpt]
      have hz' : (G * r) ^ N ≤ ‖G * (z - z₀)‖ ^ N := by
        rw [norm_mul, Real.norm_of_nonneg hG.le, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (mul_nonneg hG.le hr.le) (mul_le_mul_of_nonneg_left hz hG.le) _
      change G * ‖Bplus b (G * (z - z₀))‖ ^ 2 ≤
        G / (G * r) ^ N * (‖G * (z - z₀)‖ ^ N * ‖Bplus b (G * (z - z₀))‖ ^ 2)
      have hr' : 1 ≤ ‖G * (z - z₀)‖ ^ N / (G * r) ^ N := (le_div_iff₀ hp).mpr (by simpa using hz')
      calc
        _ = G * ‖Bplus b (G * (z - z₀))‖ ^ 2 * 1 := (mul_one _).symm
        _ ≤ G * ‖Bplus b (G * (z - z₀))‖ ^ 2 * (‖G * (z - z₀)‖ ^ N / (G * r) ^ N) :=
          mul_le_mul_of_nonneg_left hr' (mul_nonneg hG.le (sq_nonneg _))
        _ = _ := by ring
    · rw [indicator_of_notMem hz]
      unfold F
      positivity
  have hB : MemLp (Bplus (packet L u q)) 2 volume := opticalBplus_memLp (packet_positiveBand L hR u q)
  have hBi := (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).mp hB
  have hi := integral_mono (hBi.indicator hs) (hzm.const_mul (G / (G*r)^N)) hbound
  rw [integral_indicator hs, integral_const_mul, hac] at hi
  change _ ≤ B / (G * r) ^ N
  convert hi using 1
  field_simp [hG.ne', hp.ne']

/-- The literal sharp aperture captures a freely moving route packet
whenever its center is in the middle half of that opening. -/
theorem openingWindow_rawPacket_defect_sq_le (L : Route t) (hR : 0 < R) (u : t.Port) (q y : ℝ)
    (hy : y ∈ Icc (1 : ℝ) 4) (hcenter : |Lw d R + (q - portTime t u) - y * Lw d R| ≤ Lw d R / 20)
    (N : ℕ) :
    let w := radialLp (packet_positiveBand L hR u q)
    ‖w - openingWindowOperator L y w‖ ^ 2 ≤
      (∫ z : ℝ, ‖z‖ ^ N * ‖Bplus (fun a => (L.packet a : ℂ)) z‖ ^ 2) /
        (gap d R * (Lw d R / 20)) ^ N := by
  dsimp only
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have h := openingWindow_defect_sq_le L hR hy (packet_positiveBand L hR u q)
  dsimp only at h
  simp only [packet_slit_eq L hR u q, sub_self, integral_zero, zero_add] at h
  refine h.trans (le_trans ?_ (packet_spatial_tail_le L hR u q N (div_pos hL (by norm_num))))
  let z₀ := Lw d R + (q - portTime t u)
  have hsub : (openingDistanceWindow d R y)ᶜ ⊆ {z : ℝ | Lw d R / 20 ≤ |z - z₀|} := by
    intro z hz
    by_contra hb
    change ¬ Lw d R / 20 ≤ |z - z₀| at hb
    have h₁ := abs_lt.mp (lt_of_not_ge hb)
    have h₂ := abs_le.mp hcenter
    apply hz
    change (y - 0.1) * Lw d R < z ∧ z ≤ (y + 0.1) * Lw d R
    dsimp only [z₀] at h₁
    constructor <;> linarith
  have hB : MemLp (Bplus (packet L u q)) 2 volume := opticalBplus_memLp (packet_positiveBand L hR u q)
  have hBi := (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).mp hB
  exact setIntegral_mono_set hBi.integrableOn (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hsub)

end QG.Scalar.Records
