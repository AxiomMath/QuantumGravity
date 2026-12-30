import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

/-! A one-sided Fourier product bound keeps the analytic radius fixed
as the differentiated order increases. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Convolution Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private envelopeWeight envelopeWeight_measurable envelopeWeight_nonneg from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledConvolution
open private cylinderConvolutionRaw_measurable from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderConvolution
open private carrierPositiveConvolution_comm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTameConvolution
open private carrierRescaledNorm carrierRescaledNorm_const_mul eLpNorm_cylinderMode_L1_eq
  eLpNorm_cylinderMode_L2_le from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

private local instance : SFinite phaseFrequencyMeasure := by
  unfold phaseFrequencyMeasure
  infer_instance

def carrierRootWeight (ε : ℝ) (p : PhaseFrequency) : ℝ :=
  Real.sqrt (1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2)

def carrierRootMode (ε : ℝ) (d : ℕ) (f : PhaseFrequency → ℂ) : PhaseFrequency → ℂ :=
  fun p => ((carrierRootWeight ε p ^ d : ℝ) : ℂ) * f p

private theorem carrierRootWeight_measurable (ε : ℝ) : Measurable (carrierRootWeight ε) := by
  apply measurable_from_prod_countable_right
  intro l
  exact (show Continuous (fun x : Space3 => carrierRootWeight ε (l,x)) by
    unfold carrierRootWeight
    fun_prop).measurable

theorem carrierRootMode_measurable (ε : ℝ) (d : ℕ) {f : PhaseFrequency → ℂ}
    (hf : Measurable f) : Measurable (carrierRootMode ε d f) :=
  (Complex.continuous_ofReal.measurable.comp ((carrierRootWeight_measurable ε).pow_const d)).mul hf

private theorem carrierRootWeight_nonneg (ε : ℝ) (p : PhaseFrequency) : 0 ≤ carrierRootWeight ε p :=
  Real.sqrt_nonneg _

theorem norm_carrierRootMode (ε : ℝ) (d : ℕ) (f : PhaseFrequency → ℂ) (p : PhaseFrequency) :
    ‖carrierRootMode ε d f p‖ = carrierRootWeight ε p ^ d * ‖f p‖ := by
  simp only [carrierRootMode,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (carrierRootWeight_nonneg ε p) d)]

private theorem carrierRootWeight_sub_le_two (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ε : ℝ) (p q : PhaseFrequency),
      carrierRootWeight ε p ^ m ≤ C * carrierRootWeight ε q ^ m + 2 * carrierRootWeight ε (p-q) ^ m := by
  have hNear : ∀ᶠ x : ℝ in 𝓝 0, (1+2*x)^m < 2 :=
    ((continuous_const.add (continuous_const.mul continuous_id)).pow m).continuousAt.eventually
      (gt_mem_nhds (by norm_num : (1+2*0 : ℝ)^m < 2))
  have hcPos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨c,hc,hcPow⟩ := (hcPos.and (hNear.filter_mono nhdsWithin_le_nhds)).exists
  let K := 1+c⁻¹
  let C := (K+(1+c)*(K/c))^m
  have hK : 1 ≤ K := le_add_of_nonneg_right (inv_nonneg.mpr hc.le)
  have hBase : 1 ≤ K+(1+c)*(K/c) := hK.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨C,one_le_pow₀ hBase,?_⟩
  intro ε p q
  let w := envelopeWeight ε 1
  have hc' : 0 < c := hc
  have hYoung (a b : ℝ) : (a+b)^2 ≤ K*a^2 + (1+c)*b^2 := by
    have h := div_nonneg (sq_nonneg (a-c*b)) hc'.le
    have hp := (le_div_iff₀ hc').mp h
    simp only [zero_mul] at hp
    have he : c⁻¹ * (a-c*b)^2 = c⁻¹*a^2-2*a*b+c*b^2 := by
      field_simp
      ring
    have hn := mul_nonneg (inv_nonneg.mpr hc'.le) hp
    rw [he] at hn
    dsimp only [K]
    nlinarith only [hn]
  have hInt : (p.1 : ℝ) = (q.1 : ℝ) + ((p-q).1 : ℝ) := by
    change (p.1 : ℝ) = (q.1 : ℝ) + ((p.1 - q.1 : ℤ) : ℝ)
    push_cast
    ring
  have hSp : ‖p.2‖ ≤ ‖q.2‖ + ‖(p-q).2‖ := by
    simpa only [Prod.snd_sub, add_sub_cancel, add_comm] using norm_add_le q.2 (p.2-q.2)
  have hi := hYoung (q.1 : ℝ) ((p-q).1 : ℝ)
  rw [← hInt] at hi
  have hs := mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) hSp 2).trans (hYoung ‖q.2‖ ‖(p-q).2‖)) (sq_nonneg ε)
  have hsum : w p ≤ K*w q+(1+c)*w (p-q) := by
    simp only [w,envelopeWeight,pow_one]
    nlinarith only [hi,hs,hK,hc']
  have hImprove {a : ℝ} (ha : 1 ≤ a) {u v : PhaseFrequency} (huv : w u ≤ a * w v) :
      carrierRootWeight ε u ≤ a * carrierRootWeight ε v := by
    have h0 : 0 ≤ a := zero_le_one.trans ha
    have he (p : PhaseFrequency) : carrierRootWeight ε p = Real.sqrt (w p) := by
      simp only [carrierRootWeight,w,envelopeWeight,pow_one]
    rw [he,he]
    rw [← Real.sqrt_sq h0, ← Real.sqrt_mul (sq_nonneg a)]
    apply Real.sqrt_le_sqrt
    exact huv.trans (mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg h0 (sub_nonneg.mpr ha)])
      (envelopeWeight_nonneg ε 1 _))

  by_cases h : K*w q ≤ c*w (p-q)
  · have h' : w p ≤ (1+2*c)*w (p-q) := by linarith only [hsum,h]
    have hPow := pow_le_pow_left₀ (carrierRootWeight_nonneg ε p)
      (hImprove (show 1 ≤ 1+2*c by linarith) h') m
    rw [mul_pow] at hPow
    exact hPow.trans ((mul_le_mul_of_nonneg_right hcPow.le (pow_nonneg (carrierRootWeight_nonneg ε _) _)).trans
      (le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans (one_le_pow₀ hBase)) (pow_nonneg (carrierRootWeight_nonneg ε _) _))))
  · have h' : w (p-q) ≤ (K/c)*w q := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc',mul_comm]
      exact (lt_of_not_ge h).le
    have h'' : w p ≤ (K+(1+c)*(K/c))*w q := hsum.trans (by
      calc
        _ ≤ K*w q+(1+c)*((K/c)*w q) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left h' (show 0 ≤ 1+c by linarith))
        _ = _ := by ring)
    have hPow := pow_le_pow_left₀ (carrierRootWeight_nonneg ε p) (hImprove hBase h'') m
    rw [mul_pow] at hPow
    exact hPow.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (pow_nonneg (carrierRootWeight_nonneg ε _) _)))


set_option maxHeartbeats 1800000 in
/-- The cost for putting the high norm on the second factor is two at
every order. The order-dependent constant occurs only on the first factor. -/
theorem exists_carrierRootMode_convolutionRaw_one_sided (m : ℕ) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ∞ ∧ ∀ (ε : ℝ)
      {f g : PhaseFrequency → ℂ}, Measurable f → Measurable g →
      eLpNorm (carrierRootMode ε m (cylinderConvolutionRaw f g)) 2 phaseFrequencyMeasure ≤
        2 * (eLpNorm f 1 phaseFrequencyMeasure *
          eLpNorm (carrierRootMode ε m g) 2 phaseFrequencyMeasure) +
        C * (eLpNorm g 1 phaseFrequencyMeasure *
          eLpNorm (carrierRootMode ε m f) 2 phaseFrequencyMeasure) := by
  obtain ⟨C,hC,hWeight⟩ := carrierRootWeight_sub_le_two m
  refine ⟨ENNReal.ofReal C,by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hC,ENNReal.ofReal_lt_top,?_⟩
  intro ε f g hf hg
  let w := fun p => carrierRootWeight ε p ^ m
  let Vf (p : PhaseFrequency) := (w p : ℂ) * f p
  let Vg (p : PhaseFrequency) := (w p : ℂ) * g p
  let H (p : PhaseFrequency) := (w p : ℂ) * cylinderConvolutionRaw f g p
  let A := (fun p => ENNReal.ofReal 2 * ‖f p‖ₑ) ⋆ₗ[phaseFrequencyMeasure] (fun p => ‖Vg p‖ₑ)
  let B := (fun p => ENNReal.ofReal C * ‖Vf p‖ₑ) ⋆ₗ[phaseFrequencyMeasure] (fun p => ‖g p‖ₑ)
  have hW := (carrierRootWeight_measurable ε).pow_const m
  have hnon (p : PhaseFrequency) : 0 ≤ w p := pow_nonneg (carrierRootWeight_nonneg ε p) _
  have hVf : Measurable Vf := (Complex.continuous_ofReal.measurable.comp hW).mul hf
  have hVg : Measurable Vg := (Complex.continuous_ofReal.measurable.comp hW).mul hg
  have hH : Measurable H := (Complex.continuous_ofReal.measurable.comp hW).mul (cylinderConvolutionRaw_measurable hf hg)
  have hAf : Measurable (fun p => ENNReal.ofReal 2 * ‖f p‖ₑ) := measurable_const.mul hf.enorm
  have hBf : Measurable (fun p => ENNReal.ofReal C * ‖Vf p‖ₑ) := measurable_const.mul hVf.enorm
  have hpt (p : PhaseFrequency) : ‖H p‖ₑ ≤ ‖(A+B) p‖ₑ := by
    change ‖(w p : ℂ) * ∫ q, f q * g (p-q) ∂phaseFrequencyMeasure‖ₑ ≤ _
    rw [← integral_const_mul]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    simp only [A,B,Pi.add_apply,enorm_eq_self,lconvolution_def,neg_add_eq_sub]
    have hm : Measurable (fun q : PhaseFrequency => (ENNReal.ofReal 2 * ‖f q‖ₑ) * ‖Vg (p-q)‖ₑ) :=
      hAf.mul (hVg.enorm.comp (measurable_const.sub measurable_id))
    rw [← lintegral_add_left hm]
    apply lintegral_mono
    intro q
    simp only [← ofReal_norm,Vf,Vg,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (hnon p),Real.norm_of_nonneg (hnon q),
      Real.norm_of_nonneg (hnon (p-q))]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)),
      ← ENNReal.ofReal_mul (zero_le_one.trans hC),
      ← ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans hC) (mul_nonneg (hnon q) (norm_nonneg _))),
      ← ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _))
          (mul_nonneg (hnon _) (norm_nonneg _)))
        (mul_nonneg (mul_nonneg (zero_le_one.trans hC) (mul_nonneg (hnon _) (norm_nonneg _)))
          (norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (calc
      _ ≤ (C*w q+2*w (p-q)) * (‖f q‖ * ‖g (p-q)‖) :=
        mul_le_mul_of_nonneg_right (hWeight ε p q) (by positivity)
      _ = _ := by ring)
  change eLpNorm H 2 phaseFrequencyMeasure ≤ 2 *
    (eLpNorm f 1 phaseFrequencyMeasure * eLpNorm Vg 2 phaseFrequencyMeasure) +
    ENNReal.ofReal C * (eLpNorm g 1 phaseFrequencyMeasure * eLpNorm Vf 2 phaseFrequencyMeasure)
  have hScale {z : PhaseFrequency → ℂ} (hz : Measurable z) (b p : ℝ≥0∞) :
      eLpNorm (fun x => b * ‖z x‖ₑ) p phaseFrequencyMeasure ≤ b * eLpNorm z p phaseFrequencyMeasure :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (measurable_const.mul hz.enorm).aestronglyMeasurable
      (.of_forall (by simp))
  refine (eLpNorm_mono_enorm hH.aestronglyMeasurable hpt).trans
    ((eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_))
  · change eLpNorm A 2 phaseFrequencyMeasure ≤ _
    refine (cylinderPositiveConv_L2 hAf hVg.enorm).trans ?_
    rw [eLpNorm_enorm _ hVg.aestronglyMeasurable, ← mul_assoc]
    exact mul_le_mul_left (by simpa only [ENNReal.ofReal_ofNat] using hScale hf (ENNReal.ofReal 2) 1) _
  · rw [show B = (fun p => ‖g p‖ₑ) ⋆ₗ[phaseFrequencyMeasure] (fun p => ENNReal.ofReal C * ‖Vf p‖ₑ) from
      carrierPositiveConvolution_comm _ _ hBf hg.enorm]
    refine (cylinderPositiveConv_L2 hg.enorm hBf).trans ?_
    rw [eLpNorm_enorm _ hg.aestronglyMeasurable, mul_left_comm]
    exact mul_le_mul_right (hScale hVf (ENNReal.ofReal C) 2) _

private theorem carrierRootMode_two_mul (ε : ℝ) (m : ℕ) (f : PhaseFrequency → ℂ) :
    carrierRootMode ε (2*m) f = cylinderRescaledMode ε m (fun l ξ => f (l,ξ)) := by
  ext p
  simp only [carrierRootMode,carrierRootWeight,cylinderRescaledMode,pow_mul,
    Real.sq_sqrt (show 0 ≤ 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2 by positivity)]

/-- The one-sided product estimate for the integer envelope
orders in the original energy. -/
theorem exists_carrierRescaledMode_convolutionRaw_one_sided (m : ℕ) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ∞ ∧ ∀ (ε : ℝ)
      {f g : PhaseFrequency → ℂ}, Measurable f → Measurable g →
      carrierRescaledNorm ε m (fun l k => cylinderConvolutionRaw f g (l,k)) ≤
        2 * (eLpNorm f 1 phaseFrequencyMeasure *
          carrierRescaledNorm ε m (fun l k => g (l,k))) +
        C * (eLpNorm g 1 phaseFrequencyMeasure *
          carrierRescaledNorm ε m (fun l k => f (l,k))) := by
  obtain ⟨C,hC,hCtop,h⟩ := exists_carrierRootMode_convolutionRaw_one_sided (2*m)
  exact ⟨C,hC,hCtop,fun ε _ _ hf hg => by simpa only [carrierRootMode_two_mul] using h ε hf hg⟩

end QG.Scalar.Geometry.AuxiliaryPrice
