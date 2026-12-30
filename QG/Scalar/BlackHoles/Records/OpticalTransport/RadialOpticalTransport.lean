import QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalEnergy
import QG.Scalar.BlackHoles.Records.Histories.PoweredInteriorPower
import QG.Scalar.Scattering.LateTime.Groups.BoundedKernelColumns
import QG.Spectral.Calculus

/-! A bandwidth bound for the actual spectral transport form on the radial aperture. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven MeasureTheory Filter Set

variable {d : Mesh} {R : ℝ}

local notation "WaveL2" => (ℝ →₂[volume] ℂ)

open private momentum optical_momentum_band optical_band_integrable optical_Bplus_continuous
  opticalWeight opticalWeight_continuous opticalZIntegrand optical_z_eq
  from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms
open private opticsLp opticsLp_norm opticsLp_momentum_norm opNorm_le_from_inner
  from QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalEnergy
open private powerBplus_plancherel from QG.Scalar.BlackHoles.Records.Histories.PoweredInteriorPower
open private L2_norm_sq_eq_integral from QG.Scalar.Scattering.LateTime.Groups.BoundedKernelColumns

private theorem opticalBplus_memLp {f : Wave} (hf : positiveBand f) : MemLp (Bplus f) 2 volume := by
  have hcont := optical_Bplus_continuous (optical_band_integrable hf)
  obtain ⟨hi, _⟩ := powerBplus_plancherel (contDiff_infty.mpr hf.1) hf.2.1
  have hm : MemLp (fun x => Bplus f (-x)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (hcont.comp continuous_neg).aestronglyMeasurable).mpr hi
  simpa only [Function.comp_def, neg_neg] using hm.comp_measurePreserving (Measure.measurePreserving_neg volume)

private def opticalBplusLp {f : Wave} (hf : positiveBand f) : WaveL2 :=
  (opticalBplus_memLp hf).toLp (Bplus f)

private theorem opticalBplusLp_norm {f : Wave} (hf : positiveBand f) :
    ‖opticalBplusLp hf‖ = ‖radialLp hf‖ := by
  have hL {h : Wave} (L : WaveL2) (he : (L : Wave) =ᵐ[volume] h) :
      ‖L‖ ^ 2 = ∫ s, ‖h s‖ ^ 2 := by
    rw [L2_norm_sq_eq_integral]
    exact integral_congr_ae (he.mono fun x hx => by simp only [hx])
  have hNeg : (∫ s : ℝ, ‖Bplus f (-s)‖ ^ 2) = ∫ s : ℝ, ‖Bplus f s‖ ^ 2 :=
    (Measure.measurePreserving_neg volume).integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun s : ℝ => ‖Bplus f s‖ ^ 2)
  have he := (powerBplus_plancherel (contDiff_infty.mpr hf.1) hf.2.1).2
  rw [hNeg] at he
  have hs := (hL _ (opticalBplus_memLp hf).coeFn_toLp).trans
    (he.trans (hL _ (radialLp_ae hf)).symm)
  change ‖opticalBplusLp hf‖ ^ 2 = ‖radialLp hf‖ ^ 2 at hs
  nlinarith [norm_nonneg (opticalBplusLp hf), norm_nonneg (radialLp hf)]

private theorem opticalWeight_norm (a : Aperture d R) (x : ℝ) : ‖opticalWeight a x‖ ≤ 10 := by
  let y := x / Lw d R
  by_cases hy : y ∈ tsupport a.cut
  · have hy' := a.plateau.2.2.2 hy
    have hlow : (1 : ℝ) / 2 ≤ y := by linarith [hy'.1]
    have hhigh : y ≤ 6 := by linarith [hy'.2]
    have h₁ := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hlow
    have h₂ := Real.log_le_log (by linarith : 0 < y) hhigh
    rw [one_div, Real.log_inv] at h₁
    have hlog : |Real.log y| ≤ 5 := abs_le.mpr
      ⟨by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)],
        by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]⟩
    change ‖((2 * a.cut y * Real.log y : ℝ) : ℂ)‖ ≤ 10
    have hc := a.plateau.2.1 y
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hc.1]
    calc
      2 * a.cut y * |Real.log y| ≤ 2 * 1 * 5 := by gcongr; exact hc.2
      _ = 10 := by norm_num
  · have hz : a.cut y = 0 := image_eq_zero_of_notMem_tsupport hy
    change ‖((2 * a.cut y * Real.log y : ℝ) : ℂ)‖ ≤ 10
    simp [hz]

private theorem boundedWeight_pair {f g w : Wave}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hw : Continuous w)
    {K : ℝ} (hb : ∀ x, ‖w x‖ ≤ K) :
    Integrable (fun x => w x * (conj (f x) * g x)) ∧
      ‖∫ x, w x * (conj (f x) * g x)‖ ≤ K * (‖hf.toLp f‖ * ‖hg.toLp g‖) := by
  have hm : MemLp (fun x => w x * g x) 2 volume :=
    (hg.norm.const_smul K).mono' (hw.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        change ‖w x * g x‖ ≤ K * ‖g x‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
  have hpair : (fun x => ⟪hf.toLp f x, hm.toLp (fun x => w x * g x) x⟫_ℂ) =ᵐ[volume]
      fun x => w x * (conj (f x) * g x) := by
    filter_upwards [hf.coeFn_toLp, hm.coeFn_toLp] with x hx hy
    rw [RCLike.inner_apply', hx, hy]
    ring
  have hnorm : ‖hm.toLp (fun x => w x * g x)‖ ≤ K * ‖hg.toLp g‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hm.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  refine ⟨(integrable_congr hpair).mp (L2.integrable_inner _ _), ?_⟩
  rw [← integral_congr_ae hpair, ← L2.inner_def]
  calc
    _ ≤ ‖hf.toLp f‖ * ‖hm.toLp (fun x => w x * g x)‖ := norm_inner_le_norm _ _
    _ ≤ ‖hf.toLp f‖ * (K * ‖hg.toLp g‖) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = _ := by ring

variable {a : Aperture d R} (O : Optics a)

theorem optics_zForm_norm (hR : 0 < R) (u v : (Dits O.n).E) :
    ‖zForm a (O.V u) (O.V v)‖ ≤ ‖u‖ * ((30 * bandwidth R) * ‖v‖) := by
  let f := O.V u
  let g := O.V v
  have hf : positiveBand f := (O.unit u u).2
  have hg : positiveBand g := (O.unit v v).2
  have h₁ := boundedWeight_pair (opticalBplus_memLp (optical_momentum_band hf))
    (opticalBplus_memLp hg) (opticalWeight_continuous a) (opticalWeight_norm a)
  have h₂ := boundedWeight_pair (opticalBplus_memLp hf)
    (opticalBplus_memLp (optical_momentum_band hg)) (opticalWeight_continuous a)
    (opticalWeight_norm a)
  have h₁' := h₁.2
  have h₂' := h₂.2
  change _ ≤ 10 * (‖opticalBplusLp (optical_momentum_band hf)‖ * ‖opticalBplusLp hg‖) at h₁'
  change _ ≤ 10 * (‖opticalBplusLp hf‖ * ‖opticalBplusLp (optical_momentum_band hg)‖) at h₂'
  rw [opticalBplusLp_norm, opticalBplusLp_norm] at h₁' h₂'
  change _ ≤ 10 * (‖radialLp (optical_momentum_band hf)‖ * ‖opticsLp O v‖) at h₁'
  change _ ≤ 10 * (‖opticsLp O u‖ * ‖radialLp (optical_momentum_band hg)‖) at h₂'
  rw [opticsLp_norm] at h₁' h₂'
  have hIB : 0 ≤ bandwidth R := div_nonneg (sq_nonneg _) hR.le
  have hsum : opticalZIntegrand a f g =
      (fun x => opticalWeight a x * (conj (Bplus (momentum f) x) * Bplus g x)) +
      (fun x => opticalWeight a x * (conj (Bplus f x) * Bplus (momentum g) x)) := by
    funext x
    exact mul_add _ _ _
  change ‖zForm a f g‖ ≤ _
  rw [optical_z_eq, hsum]
  simp only [Pi.add_apply]
  rw [integral_add h₁.1 h₂.1, norm_div, norm_neg]
  simp only [Complex.norm_two]
  calc
    _ ≤ (10 * (‖radialLp (optical_momentum_band hf)‖ * ‖v‖) +
          10 * (‖u‖ * ‖radialLp (optical_momentum_band hg)‖)) / 2 := by
      exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add h₁' h₂')) (by norm_num)
    _ ≤ (10 * (((3 * bandwidth R) * ‖u‖) * ‖v‖) +
          10 * (‖u‖ * ((3 * bandwidth R) * ‖v‖))) / 2 := by
      gcongr
      · exact opticsLp_momentum_norm O u
      · exact opticsLp_momentum_norm O v
    _ = _ := by ring

private def opticsTransportLinear : (Dits O.n).E →ₗ[ℂ] (Dits O.n).E :=
  O.Z.operator.toFun.comp (LinearMap.id.codRestrict O.Z.operator.domain
    fun v => ((O.forms 0 v).2.choose_spec.1).choose)

private theorem opticsTransportLinear_graph (v : (Dits O.n).E) :
    Graph O.Z.operator v (opticsTransportLinear O v) :=
  ⟨_, rfl⟩

private theorem opticsTransportLinear_form (u v : (Dits O.n).E) :
    ⟪u, opticsTransportLinear O v⟫_ℂ = zForm a (O.V u) (O.V v) := by
  obtain ⟨w, hw, hform⟩ := (O.forms u v).2
  rwa [QG.Spectral.graphUnique (opticsTransportLinear_graph O v) hw]

/-- The actual spectral graph is everywhere defined on the finite radial aperture. -/
def opticsTransport : Op (Dits O.n) :=
  (opticsTransportLinear O).toContinuousLinearMap

theorem opticsTransport_graph (v : (Dits O.n).E) :
    Graph O.Z.operator v (opticsTransport O v) :=
  opticsTransportLinear_graph O v

theorem opticsTransport_norm (hR : 0 < R) :
    ‖opticsTransport O‖ ≤ 30 * bandwidth R := by
  apply opNorm_le_from_inner _ (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hR.le))
  intro u v
  change ‖⟪u, opticsTransportLinear O v⟫_ℂ‖ ≤ _
  rw [opticsTransportLinear_form]
  exact optics_zForm_norm O hR u v

end QG.Scalar.Records
