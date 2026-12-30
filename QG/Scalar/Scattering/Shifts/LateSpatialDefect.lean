import QG.Scalar.Scattering.Shifts.FieldShiftKernel
import QG.Scalar.Scattering.Shifts.LateSpatialArea

/-! Norm price of replacing the hard spatial slab by two ramps. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering

open ScalarModel Canonical.HardShift

open private fieldShiftKernel_coeff_ne_zero from QG.Scalar.Scattering.Shifts.FieldShiftKernel
open private FieldFibreBound.linear_bound FieldFibreBound.rows_integrable
  from QG.Scalar.Scattering.UpperClock.TrialRows.FieldFibreOperator
open private hardShift_mass_pos from QG.Scalar.Scattering.Shifts.HardShiftWindow
open private lateSpatialArea_measurable_cone from QG.Scalar.Scattering.Shifts.LateSpatialArea
open private measurable_shiftTotal from QG.Scalar.Scattering.Shifts.HardShiftMeasurable

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

private local instance : SFinite occupationLegMeasure := by
  unfold occupationLegMeasure
  infer_instance

private local instance : SFinite hardShiftOutgoingFibreMeasure := by
  unfold hardShiftOutgoingFibreMeasure
  infer_instance

def lateSpatialRamp (r : ℝ) : ℝ := min (max r 0) 1

def lateSpatialMask (ε η : ℝ) (k : Shell 3) : ℝ :=
  lateSpatialRamp ((energy k - ε)/η) * lateSpatialRamp ((lateSpatialCone k - η)/η)

def lateSpatialKernel (c : Constants) (B ε η : ℝ) (n : ℕ)
    (i : Fin 2) (a : Spins 3) (s : Spins 2)
    (z : (Shell n × Space3) × HardShiftOutgoingFibre × Sample) : ℂ :=
  (lateSpatialMask ε η (fieldShiftOut.point (z.1.2,z.2.1)) : ℂ) *
    fieldShiftKernel c B ε n i a s z

private theorem lateSpatialMask_bounds (ε η : ℝ) (k : Shell 3) :
    0 ≤ lateSpatialMask ε η k ∧ lateSpatialMask ε η k ≤ 1 := by
  have hr (r : ℝ) : 0 ≤ lateSpatialRamp r ∧ lateSpatialRamp r ≤ 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  unfold lateSpatialMask
  refine ⟨mul_nonneg (hr _).1 (hr _).1, ?_⟩
  calc
    _ ≤ 1 * lateSpatialRamp ((lateSpatialCone k - η)/η) :=
      mul_le_mul_of_nonneg_right (hr _).2 (hr _).1
    _ ≤ 1 := by rw [one_mul]; exact (hr _).2

private theorem lateSpatialMask_eq_one {ε η : ℝ} {k : Shell 3}
    (hη : 0 < η) (he : ε + η ≤ energy k) (ha : 2*η ≤ lateSpatialCone k) :
    lateSpatialMask ε η k = 1 := by
  have hr (r : ℝ) (h : 1 ≤ r) : lateSpatialRamp r = 1 :=
    min_eq_right (h.trans (le_max_left _ _))
  have h₁ : 1 ≤ (energy k - ε)/η := (le_div_iff₀ hη).mpr (by linarith only [he])
  have h₂ : 1 ≤ (lateSpatialCone k - η)/η := (le_div_iff₀ hη).mpr (by linarith only [ha])
  simp only [lateSpatialMask, hr _ h₁, hr _ h₂, one_mul]

private theorem lateSpatialMask_measurable (ε η : ℝ) : Measurable (lateSpatialMask ε η) := by
  have hr : Measurable lateSpatialRamp := by unfold lateSpatialRamp; fun_prop
  have he : Measurable energy := measurable_shiftTotal.fst
  exact (hr.comp ((he.sub_const ε).div_const η)).mul
    (hr.comp ((lateSpatialArea_measurable_cone.sub_const η).div_const η))

/-- Multiplying by the two ramps preserves the uniform fibre bound. -/
theorem late_spatial_kernel_bound {c : Constants} {B ε : ℝ}
    (hB : 0 < B) (hb : B ≤ c.mass/2) (hε : 0 < ε) (hεm : ε ≤ c.mass)
    (η : ℝ) (n : ℕ) (i : Fin 2) (a : Spins 3) (s : Spins 2) :
    FieldFibreBound (fieldChartBase n) sampleMeasure hardShiftOutgoingFibreMeasure
      (lateSpatialKernel c B ε η n i a s) := by
  let H := fieldShiftKernel_bound hB hb hε hεm n i a s
  have hm : Measurable (lateSpatialKernel c B ε η n i a s) :=
    (Complex.continuous_ofReal.measurable.comp
      ((lateSpatialMask_measurable ε η).comp
        (fieldShiftOut.measurable.comp (measurable_fst.snd.prodMk measurable_snd.fst)))).mul
      H.measurable
  obtain ⟨A, hA, hH⟩ := H.bound
  refine ⟨hm, A, hA, ?_⟩
  filter_upwards [hH] with b hb
  have hz : ∀ z, ‖lateSpatialKernel c B ε η n i a s (b,z)‖ ≤
      ‖fieldShiftKernel c B ε n i a s (b,z)‖ := by
    intro z
    have ⟨h₀,h₁⟩ := lateSpatialMask_bounds ε η (fieldShiftOut.point (b.2,z.1))
    rw [lateSpatialKernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg h₀]
    exact (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans_eq (one_mul _)
  have hsq := hb.1.integrable_norm_pow (by norm_num)
  have hsm : AEStronglyMeasurable (fun z => lateSpatialKernel c B ε η n i a s (b,z))
      (hardShiftOutgoingFibreMeasure.prod sampleMeasure) :=
    (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hle := ae_of_all (hardShiftOutgoingFibreMeasure.prod sampleMeasure)
    (fun z => pow_le_pow_left₀ (norm_nonneg _) (hz z) 2)
  have hIsq : Integrable (fun z => ‖lateSpatialKernel c B ε η n i a s (b,z)‖ ^ 2)
      (hardShiftOutgoingFibreMeasure.prod sampleMeasure) :=
    hsq.mono' (hsm.norm.pow 2) (hle.mono fun _ h => by
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  exact ⟨(memLp_two_iff_integrable_sq_norm hsm).mpr hIsq,
    (integral_mono_ae hIsq hsq hle).trans hb.2⟩

private theorem lateSpatialDefect_pointwise {c : Constants} {B ε η M : ℝ}
    (hB : 0 < B) (hb : B ≤ c.mass/2) (hε : 0 < ε) (hη : 0 < η)
    (n : ℕ) (i : Fin 2) (a : Spins 3) (s : Spins 2)
    (hM : ∀ v o z, ε ≤ o.1 → |hardShiftReverseCoeff c B c.mass v i a s o z| ≤ M)
    (b : Shell n × Space3) (z : HardShiftOutgoingFibre × Sample) :
    ‖fieldShiftKernel c B ε n i a s (b,z) - lateSpatialKernel c B ε η n i a s (b,z)‖ ^ 2 ≤
      (lateSpatialBad c.mass ε η b.2).indicator (fun _ => M^2) z := by
  let K := fieldShiftKernel c B ε n i a s (b,z)
  let k := fieldShiftOut.point (b.2,z.1)
  let m := lateSpatialMask ε η k
  let R := lateSpatialBad c.mass ε η b.2
  have hd : fieldShiftKernel c B ε n i a s (b,z) - lateSpatialKernel c B ε η n i a s (b,z) =
      ((1-m : ℝ) : ℂ) * K := by
    change K - (m : ℂ)*K = _
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  rw [hd]
  by_cases hK : K = 0
  · simp only [hK, mul_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact indicator_nonneg (fun _ _ => sq_nonneg _) z
  obtain ⟨he,hc⟩ := fieldShiftKernel_coeff_ne_zero hK
  have hdom : hardShiftToOutput b.2 z.1 ∈ hardShiftOutputDomain :=
    (fieldShiftKernel_support b z.1 z.2 hK).2
  have hbox := hardShiftReverseCoeff_mem_boxes c hB hb hε he.le hc
  by_cases hz : z ∈ R
  · have hnorm : ‖K‖ ≤ M := by
      dsimp only [K]
      rw [fieldShiftKernel, ite_eq_left he, Complex.norm_real, Real.norm_eq_abs]
      exact hM b.2 z.1 z.2 he.le
    have ⟨hm₀,hm₁⟩ := lateSpatialMask_bounds ε η k
    have hlarge : ‖((1-m : ℝ) : ℂ) * K‖ ≤ M := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hm₁)]
      exact ((mul_le_mul_of_nonneg_right (sub_le_self _ hm₀) (norm_nonneg _)).trans_eq
        (one_mul _)).trans hnorm
    rw [show (lateSpatialBad c.mass ε η b.2).indicator (fun _ => M^2) z = M^2 from
      indicator_of_mem hz _]
    exact pow_le_pow_left₀ (norm_nonneg _) hlarge 2
  · have heq : energy k = z.1.1 :=
      congrArg Prod.fst (hardShiftTriple_total hdom.1 hdom.2 z.1.2.2)
    have hcover : z.1.1 < ε + η ∨ lateSpatialCone k < 2*η → z ∈ R := by
      rintro (ht | ha)
      · exact ⟨hbox.1.1, hbox.1.2.1.2, hbox.2.2.1, Or.inl ht⟩
      · exact ⟨hbox.1.1, hbox.1.2.1.2, hbox.2.2.1, Or.inr ⟨hdom,ha⟩⟩
    have hn := not_or.mp (mt hcover hz)
    have hm : m = 1 := lateSpatialMask_eq_one hη (heq ▸ le_of_not_gt hn.1) (le_of_not_gt hn.2)
    simp only [hm, sub_self, Complex.ofReal_zero, zero_mul, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact indicator_nonneg (fun _ _ => sq_nonneg _) z

set_option maxHeartbeats 950000 in
/-- The operator norm cost of smoothing is at most the uniform slab
coefficient bound times the square root of the discarded fibre measure. -/
theorem late_spatial_defect (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ {B ε η M : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
      (hε : 0 < ε) (hεm : ε ≤ c.mass) (_hη : 0 < η) (_hM : 0 ≤ M)
      (n : ℕ) (i : Fin 2) (a : Spins 3) (s : Spins 2),
      (∀ v o z, ε ≤ o.1 → |hardShiftReverseCoeff c B c.mass v i a s o z| ≤ M) →
      ‖(fieldShiftKernel_bound hB hb hε hεm n i a s).operator -
        (late_spatial_kernel_bound hB hb hε hεm η n i a s).operator‖ ≤ C*M*Real.sqrt η := by
  obtain ⟨A, hA, harea⟩ := late_spatial_area (hardShift_mass_pos c)
  refine ⟨Real.sqrt A, Real.sqrt_nonneg _, ?_⟩
  intro B ε η M hB hb hε hεm hη hM n i a s hcoeff
  let μ := sampleMeasure
  let ν := hardShiftOutgoingFibreMeasure
  let σ := fieldChartBase n
  let K := fieldShiftKernel c B ε n i a s
  let L := lateSpatialKernel c B ε η n i a s
  let J := fun p => K p - L p
  let HK := fieldShiftKernel_bound hB hb hε hεm n i a s
  let HL := late_spatial_kernel_bound hB hb hε hεm η n i a s
  let Q := M^2*(A*η)
  have hQ : 0 ≤ Q := mul_nonneg (sq_nonneg M) (mul_nonneg hA hη.le)
  have hJ : Measurable J := HK.measurable.sub HL.measurable
  have hrows : ∀ᵐ b ∂σ, MemLp (fun z => J (b,z)) 2 (ν.prod μ) ∧
        (∫ z, ‖J (b,z)‖ ^ 2 ∂ν.prod μ) ≤ Q := by
    refine ae_of_all _ fun b => ?_
    let R := lateSpatialBad c.mass ε η b.2
    let G := R.indicator (fun _ => M^2)
    have hR := measurableSet_lateSpatialBad c.mass ε η b.2
    have hareaR : (ν.prod μ) R ≤ ENNReal.ofReal (A*η) := harea ε hε η hη b.2
    have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hareaR
    have hG : Integrable G (ν.prod μ) :=
      (integrableOn_const hfin).integrable_indicator hR
    have hle : ∀ᵐ z ∂ν.prod μ, ‖J (b,z)‖ ^ 2 ≤ G z :=
      ae_of_all _ (lateSpatialDefect_pointwise hB hb hε hη n i a s hcoeff b)
    have hsm : AEStronglyMeasurable (fun z => J (b,z)) (ν.prod μ) :=
      (hJ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hI : Integrable (fun z => ‖J (b,z)‖ ^ 2) (ν.prod μ) :=
      hG.mono' (hsm.norm.pow 2) (hle.mono fun z h => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
    refine ⟨(memLp_two_iff_integrable_sq_norm hsm).mpr hI, (integral_mono_ae hI hG hle).trans ?_⟩
    change (∫ z, R.indicator (fun _ => M^2) z ∂ν.prod μ) ≤ Q
    rw [integral_indicator hR, setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hareaR).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hA hη.le))) (sq_nonneg _)
  let HJ : FieldFibreBound σ μ ν J := ⟨hJ, Q, hQ, hrows⟩
  have hop : HK.operator - HL.operator = HJ.operator := by
    ext u : 1
    rw [sub_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (HK.operator u) (HL.operator u), HK.operator_ae u,
      HL.operator_ae u, HJ.operator_ae u,
      FieldFibreBound.rows_integrable HK (Lp.memLp u),
      FieldFibreBound.rows_integrable HL (Lp.memLp u)] with p hp hk hl hj hki hli
    rw [hp, Pi.sub_apply, hk, hl, hj]
    simp only [J, sub_mul]
    exact (integral_sub hki hli).symm
  change ‖HK.operator - HL.operator‖ ≤ _
  rw [hop]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have hu := FieldFibreBound.linear_bound HJ hQ hrows u
  change ‖HJ.operator u‖ ≤ Real.sqrt Q * ‖u‖ at hu
  have hs : Real.sqrt Q = Real.sqrt A * M * Real.sqrt η := by
    dsimp only [Q]
    rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM, Real.sqrt_mul hA]
    ring
  rwa [hs] at hu

end QG.Scalar.Scattering
