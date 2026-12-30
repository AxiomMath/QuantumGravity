import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPackets
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorPhase
import QG.Scalar.BlackHoles.Evaporation.Observations.EarGram

/-! The normalized scalar precursor axis and its ordinary energy law. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ContDiff ENNReal InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null
open QG.Boson QG.Recognition QG.Witness QG.Scalar.Laboratory

namespace QG.Scalar.Binding.ReceiptPrecursorAxis

open ReceiptPrecursor
open private receiptAngle from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPackets
open private momentumDensity from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursor

/-- The radial profile in ordinary momentum units, with inner edge `η`. -/
def profile (η : ℝ) : ℝ → ℝ := receiptPacketProfile η (η / 2) (η / 2)

theorem profile_support {η : ℝ} (hη : 0 < η) : Function.support (profile η) = Ioo η (2 * η) := by
  unfold profile
  rw [receiptPacketProfile_support (half_pos hη) (half_pos hη)]
  congr 1
  ring

theorem profile_scale {η : ℝ} (hη : 0 < η) (r : ℝ) :
    profile η r = (Real.sqrt η)⁻¹ * profile 1 (r / η) := by
  have h₁ : (r - η) / (η / 2) = (r / η - 1) / (1 / 2) := by
    field_simp [hη.ne']
  have h₂ : (r - η - η / 2) / (η / 2) = (r / η - 1 - 1 / 2) / (1 / 2) := by
    field_simp [hη.ne']
  have hroot : Real.sqrt (η / 2) = Real.sqrt η * Real.sqrt (1 / 2) := by
    rw [← Real.sqrt_mul hη.le]
    congr 1
    ring
  unfold profile receiptPacketProfile receiptAngle
  rw [h₁, h₂, hroot, mul_inv]
  ring

private def packets {η : ℝ} (hη : 0 < η) : BandPackets :=
  receiptBandPackets hη (half_pos hη) le_rfl

private theorem wave_eq {η : ℝ} (hη : 0 < η) (r : ℝ) :
    bandWave (packets hη) 0 r = (profile η r : ℂ) := by
  simp [bandWave, cis, packets, receiptBandPackets, profile]

/-- The ordinary smooth radial mode has only the scalar monopole component. -/
def axis (H : Harmonics) {η : ℝ} (hη : 0 < η) : Amp := mode H monopole (bandWave (packets hη) 0)

private theorem monopole_constant (H : Harmonics) (k : Space3) :
    H.atMode monopole k = H.atMode monopole 0 := by
  have h := H.homogeneous 0 monopole.component 0 k
  simpa [Harmonics.atMode, monopole] using h.symm

private theorem monopole_nonzero (H : Harmonics) : H.atMode monopole 0 ≠ 0 := by
  intro hz
  have hc (k : Space3) : H.Y 0 monopole.component k = 0 :=
    (monopole_constant H k).trans hz
  have hn := H.orthogonal 0 0 monopole.component monopole.component
  simp [hc] at hn

/-- A real radial formula for the scalar component. -/
theorem axis_scalar (H : Harmonics) {η : ℝ} (hη : 0 < η) (k : Space3) :
    axis H hη k sc = (↑(profile η ‖k‖ * H.atMode monopole 0 / ‖k‖) : ℂ) := by
  have hf (n : Space3) : angularFiber H monopole n sc = H.atMode monopole n := rfl
  simp only [axis, mode, wave_eq, hf, monopole_constant, Complex.ofReal_mul, Complex.ofReal_div]

theorem axis_tensor (H : Harmonics) {η : ℝ} (hη : 0 < η)
    (k : Space3) (i j : Axis) : axis H hη k (tt i j) = 0 := by
  simp [axis, mode, angularFiber, monopole, tt]

theorem axis_real (H : Harmonics) {η : ℝ} (hη : 0 < η) : realMate (axis H hη) = axis H hη := by
  funext k i
  rcases i with ⟨i, j⟩ | ⟨⟩
  · change conj (axis H hη (-k) (tt i j)) = axis H hη k (tt i j)
    simp [axis_tensor]
  · change conj (axis H hη (-k) sc) = axis H hη k sc
    simp [axis_scalar]

/-- Dilation to unit inner edge recovers the same fixed momentum-space profile. -/
theorem axis_rescale (H : Harmonics) {η : ℝ} (hη : 0 < η) :
    dilate η (axis H hη) = axis H one_pos := by
  have hpow : η ^ (3 / 2 : ℝ) = η * Real.sqrt η := by
    calc
      _ = η ^ ((1 : ℝ) + 1 / 2) := by norm_num
      _ = _ := by rw [Real.rpow_add hη, Real.rpow_one, ← Real.sqrt_eq_rpow]
  funext k i
  rcases i with ⟨i, j⟩ | ⟨⟩
  · change dilate η (axis H hη) k (tt i j) = axis H one_pos k (tt i j)
    simp [dilate, axis_tensor]
  · change dilate η (axis H hη) k sc = axis H one_pos k sc
    rw [dilate, axis_scalar, axis_scalar, norm_smul, Real.norm_of_nonneg hη.le, profile_scale hη,
      show η * ‖k‖ / η = ‖k‖ by field_simp, hpow, ← Complex.ofReal_mul]
    congr 1
    by_cases hk : ‖k‖ = 0
    · simp [hk]
    · field_simp [hη.ne', (Real.sqrt_pos.mpr hη).ne', hk]

theorem axis_support (H : Harmonics) {η : ℝ} (hη : 0 < η) :
    Function.support (axis H hη) = {k : Space3 | η < ‖k‖ ∧ ‖k‖ < 2 * η} := by
  ext k
  rw [Function.mem_support]
  change (axis H hη k ≠ 0) ↔ (η < ‖k‖ ∧ ‖k‖ < 2 * η)
  constructor
  · intro hk
    have hp : ‖k‖ ∈ Function.support (profile η) := by
      intro hp
      apply hk
      funext i
      rcases i with ⟨i, j⟩ | ⟨⟩
      · exact axis_tensor H hη k i j
      · change axis H hη k sc = 0
        simp [axis_scalar, hp]
    rwa [profile_support hη] at hp
  · intro hk hz
    have hp : ‖k‖ ∈ Function.support (profile η) := by
      rwa [profile_support hη]
    have hscalar := congrFun hz sc
    rw [axis_scalar] at hscalar
    exact (div_ne_zero (mul_ne_zero hp (monopole_nonzero H)) (hη.trans hk.1).ne')
      (Complex.ofReal_eq_zero.mp hscalar)

private theorem axis_vanishes_below (H : Harmonics) {η : ℝ} (hη : 0 < η)
    {k : Space3} (hk : ‖k‖ < η) : axis H hη k = 0 := by
  by_contra hz
  have hs : k ∈ Function.support (axis H hη) := hz
  rw [axis_support H hη] at hs
  exact (asymm hk hs.1)

theorem axis_smooth (H : Harmonics) {η : ℝ} (hη : 0 < η) (i : Component) :
    ContDiff ℝ ∞ (fun k => axis H hη k i) := by
  rcases i with ⟨i, j⟩ | ⟨⟩
  · change ContDiff ℝ ∞ (fun k => axis H hη k (tt i j))
    simpa only [axis_tensor] using (contDiff_const (c := (0 : ℂ)) (E := Space3))
  · change ContDiff ℝ ∞ (fun k => axis H hη k sc)
    apply contDiff_iff_contDiffAt.mpr
    intro k
    by_cases hk : k = 0
    · subst k
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0 : Space3) hη] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      simp [axis_vanishes_below H hη hy]
    · simp_rw [axis_scalar]
      have hr : ContDiffAt ℝ ∞ (fun k : Space3 => ‖k‖) k := contDiffAt_norm ℝ hk
      have hp : ContDiff ℝ ∞ (profile η) := receiptPacketProfile_smooth _ _ _ _
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp k
        (((hp.contDiffAt.comp k hr).mul contDiffAt_const).div hr (norm_ne_zero_iff.mpr hk))

theorem axis_contDiff (H : Harmonics) {η : ℝ} (hη : 0 < η) : ContDiff ℝ ∞ (axis H hη) :=
  contDiff_pi.mpr (axis_smooth H hη)

theorem axis_valid (H : Harmonics) {η : ℝ} (hη : 0 < η) : Amplitude (axis H hη) := by
  apply QG.Scalar.Evaporation.positiveBand_mode_valid
  have hw : bandWave (packets hη) 0 = fun k => ((packets hη).g k : ℂ) := funext (wave_eq hη)
  rw [hw]
  exact (packets hη).positive.2

theorem axis_unit (H : Harmonics) {η : ℝ} (hη : 0 < η) :
    pairAmp (axis H hη) (axis H hη) = 1 := by
  simp [axis, QG.Scalar.Evaporation.mode_pair, bandWave_orthogonal]

/-- The radial law uses Lebesgue measure on the physical radius. The angular
normalization and the inverse-radius factor are accounted for by the mode Gram identity. -/
def radialLaw (η : ℝ) : Measure ℝ := volume.withDensity (fun r => ENNReal.ofReal (profile η r ^ 2))

theorem axis_radialLaw (H : Harmonics) {η : ℝ} (hη : 0 < η) :
    (axisMomentum (axis H hη)).map (fun k => ‖k‖) = radialLaw η := by
  ext s hs
  let t : Set Space3 := (fun k => ‖k‖) ⁻¹' s
  let a := axis H hη
  let f : Wave := fun r => (profile η r : ℂ)
  let d (k : Space3) : ℝ := ∑ i, ‖a k i‖ ^ 2
  have ht : MeasurableSet t := measurable_norm hs
  have ha : mode H monopole f = a := by
    unfold a axis
    rw [show bandWave (packets hη) 0 = f from funext (wave_eq hη)]
  have hmask (k : Space3) : mode H monopole (s.indicator f) k = t.indicator a k := by
    funext i
    by_cases hk : k ∈ t
    · rw [indicator_of_mem hk]
      unfold mode
      rw [indicator_of_mem (show ‖k‖ ∈ s from hk)]
      exact congrFun (congrFun ha k) i
    · rw [indicator_of_notMem hk]
      simp [mode, indicator_of_notMem (show ‖k‖ ∉ s from hk)]
  have hLeft : pairAmp a (mode H monopole (s.indicator f)) = ∫ k in t, (d k : ℂ) := by
    rw [pairAmp, ← integral_indicator ht]
    apply integral_congr_ae
    exact ae_of_all _ fun k => by
      change (∑ i, conj (a k i) * mode H monopole (s.indicator f) k i) =
        t.indicator (fun k => (d k : ℂ)) k
      rw [hmask]
      by_cases hk : k ∈ t
      · simp [hk, d, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
      · simp [hk]
  have hRight : waveGram f (s.indicator f) = ∫ r in s, ((profile η r ^ 2 : ℝ) : ℂ) := by
    rw [waveGram, ← integral_indicator measurableSet_Ioi, ← integral_indicator hs]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      by_cases hr : 0 < r
      · by_cases hrs : r ∈ s <;> simp [hr, hrs, f, pow_two]
      · have hz : profile η r = 0 := by
          by_contra hp
          have h : r ∈ Function.support (profile η) := hp
          rw [profile_support hη] at h
          exact hr (hη.trans h.1)
        by_cases hrs : r ∈ s <;> simp [hr, hrs, hz]
  have hGram : (∫ k in t, (d k : ℂ)) = ∫ r in s, ((profile η r ^ 2 : ℝ) : ℂ) := by
    rw [← hLeft, ← ha, QG.Scalar.Evaporation.mode_pair, ite_eq_left rfl, hRight]
  have hReal : (∫ k in t, d k) = ∫ r in s, profile η r ^ 2 := by
    apply Complex.ofReal_injective
    simpa only [integral_complex_ofReal] using hGram
  have hId : Integrable d volume :=
    integrable_finsetSum _ fun i _ => sqInt ((axis_valid H hη).1 i)
  have hcp : HasCompactSupport (profile η) := by
    change IsCompact (tsupport (receiptPacketProfile η (η / 2) (η / 2)))
    rw [receiptPacketProfile_tsupport (half_pos hη) (half_pos hη)]
    exact isCompact_Icc
  have hcont : Continuous (profile η) := (receiptPacketProfile_smooth _ _ _ 0).continuous
  have hIp : Integrable (fun r => profile η r ^ 2) := by
    have h : Integrable (profile η * profile η) :=
      (hcont.mul hcont).integrable_of_hasCompactSupport (hcp.mul_right (f' := profile η))
    simpa only [pow_two, Pi.mul_def] using h
  rw [Measure.map_apply measurable_norm hs, axisMomentum, withDensity_apply _ ht,
    radialLaw, withDensity_apply _ hs]
  change (∫⁻ k in t, ENNReal.ofReal (d k)) = ∫⁻ r in s, ENNReal.ofReal (profile η r ^ 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hId.integrableOn
    (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hIp.integrableOn (ae_of_all _ fun _ => sq_nonneg _),
    hReal]

theorem radialLaw_univ {η : ℝ} (hη : 0 < η) (H : Harmonics) : radialLaw η univ = 1 := by
  rw [← axis_radialLaw H hη, Measure.map_apply measurable_norm MeasurableSet.univ, preimage_univ]
  exact axisMomentum_univ _ (axis_valid H hη) (axis_unit H hη)

section Energy

variable {K : Hilbert} {hbar : ℝ}

/-- The ordinary two-particle free energy is the sum of two independent radial draws
weighted by `hbar`. -/
theorem vacuum_energy_law (F : Fock K hbar) (H : Harmonics) {η : ℝ} (hη : 0 < η) :
    F.energy.law (precursor F (axis H hη) (axis_valid H hη) (axis_unit H hη) F.o) =
      ((radialLaw η).prod (radialLaw η)).map (fun p => hbar * (p.1 + p.2)) := by
  let a := axis H hη
  let μ := axisMomentum a
  let S (p : ℝ × ℝ) := hbar * (p.1 + p.2)
  let N : Space3 × Space3 → ℝ × ℝ := Prod.map (fun k => ‖k‖) (fun k => ‖k‖)
  have hN : Measurable N := measurable_norm.prodMap measurable_norm
  let _ : IsProbabilityMeasure μ := ⟨axisMomentum_univ a (axis_valid H hη) (axis_unit H hη)⟩
  have hS : Measurable S := by unfold S; fun_prop
  have hd : Measurable (momentumDensity a) := by
    unfold momentumDensity
    simpa only [Finset.sum_apply] using
      (Finset.measurable_sum Finset.univ fun i _ =>
        ((axis_smooth H hη i).continuous.measurable.norm.pow_const 2)).ennreal_ofReal
  have hProd : μ.prod μ = ((volume : Measure Space3).prod volume).withDensity
      (fun p => momentumDensity a p.1 * momentumDensity a p.2) := by
    exact prod_withDensity₀ hd.aemeasurable hd.aemeasurable
  ext s hs
  let g : ℝ → ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := measurable_const.indicator hs
  change F.energy.law (precursor F a (axis_valid H hη) (axis_unit H hη) F.o) s =
    (((radialLaw η).prod (radialLaw η)).map S) s
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    energy_lintegral_two_shell F a (axis_valid H hη) (axis_unit H hη) hg,
    ← axis_radialLaw H hη, Measure.map_prod_map μ μ measurable_norm measurable_norm,
    lintegral_map hg hS]
  have hmap : (∫⁻ p, g (S p) ∂(μ.prod μ).map N) = ∫⁻ p, g (S (N p)) ∂μ.prod μ :=
    lintegral_map (hg.comp hS) hN
  let d (p : Space3 × Space3) := momentumDensity a p.1 * momentumDensity a p.2
  let φ (p : Space3 × Space3) := d p * g (S (N p))
  have hweighted :
      (∫⁻ p, g (S (N p)) ∂((volume : Measure Space3).prod volume).withDensity d) =
        ∫⁻ p, φ p ∂(volume : Measure Space3).prod volume :=
    lintegral_withDensity_eq_lintegral_mul₀ ((hd.comp measurable_fst).mul
      (hd.comp measurable_snd)).aemeasurable (hg.comp (hS.comp hN)).aemeasurable
  rw [hmap, hProd, hweighted]
  refine (lintegral_congr (g := fun k => φ (MeasurableEquiv.finTwoArrow k)) ?_).trans
    ((volume_preserving_finTwoArrow Space3).lintegral_map_equiv φ _).symm
  intro k
  rw [freeTotal_time, Fin.sum_univ_two]
  change momentumDensity a (k 0) * momentumDensity a (k 1) * g (hbar * ‖k 0‖ + hbar * ‖k 1‖) =
    momentumDensity a (k 0) * momentumDensity a (k 1) * g (hbar * (‖k 0‖ + ‖k 1‖))
  rw [mul_add]

/-- The ordinary vacuum-output energy has twice the exact radial one-particle mean. -/
theorem vacuum_energy_mean (F : Fock K hbar) (hh : 0 ≤ hbar)
    (H : Harmonics) {η : ℝ} (hη : 0 < η) :
    (∫⁻ e, ENNReal.ofReal e ∂F.energy.law
        (precursor F (axis H hη) (axis_valid H hη) (axis_unit H hη) F.o)) =
      2 * ∫⁻ r, ENNReal.ofReal (hbar * r) ∂radialLaw η := by
  rw [precursor_vacuum_energy F _ (axis_valid H hη) (axis_unit H hη) hh,
    ← axis_radialLaw H hη, lintegral_map (by fun_prop) measurable_norm]

/-- The vacuum-output energy is carried by the doubled annulus. -/
theorem vacuum_energy_support (F : Fock K hbar) (hh : 0 ≤ hbar)
    (H : Harmonics) {η : ℝ} (hη : 0 < η) :
    F.energy.law (precursor F (axis H hη) (axis_valid H hη) (axis_unit H hη) F.o)
      (Icc (2 * hbar * η) (4 * hbar * η))ᶜ = 0 := by
  rw [show 2 * hbar * η = 2 * (hbar * η) by ring,
    show 4 * hbar * η = 2 * (hbar * (2 * η)) by ring]
  apply precursor_vacuum_energy_support F _ (axis_valid H hη) (axis_unit H hη)
  intro k i hk
  have hs : k ∈ Function.support (axis H hη) := fun h => hk (congrFun h i)
  rw [axis_support H hη] at hs
  exact ⟨mul_le_mul_of_nonneg_left hs.1.le hh, mul_le_mul_of_nonneg_left hs.2.le hh⟩

/-- Explicit upper budget for the true ordinary free-energy mean. -/
theorem vacuum_energy_budget (F : Fock K hbar) (hh : 0 ≤ hbar)
    (H : Harmonics) {η : ℝ} (hη : 0 < η) :
    (∫⁻ e, ENNReal.ofReal e ∂F.energy.law
        (precursor F (axis H hη) (axis_valid H hη) (axis_unit H hη) F.o)) ≤
      ENNReal.ofReal (4 * hbar * η) := by
  let p := F.energy.law (precursor F (axis H hη) (axis_valid H hη) (axis_unit H hη) F.o)
  have hp : p univ = 1 := by
    let _ : IsProbabilityMeasure (radialLaw η) := ⟨radialLaw_univ hη H⟩
    change p univ = _
    rw [show p = _ from vacuum_energy_law F H hη, Measure.map_apply (by fun_prop) MeasurableSet.univ,
      preimage_univ]
    exact measure_univ
  have hband : ∀ᵐ e ∂p, e ∈ Icc (2 * hbar * η) (4 * hbar * η) :=
    ae_iff.mpr (vacuum_energy_support F hh H hη)
  calc
    _ ≤ ∫⁻ _e, ENNReal.ofReal (4 * hbar * η) ∂p := by
      apply lintegral_mono_ae
      exact hband.mono fun _ he => ENNReal.ofReal_le_ofReal he.2
    _ = _ := by rw [lintegral_const, hp, mul_one]

/-- The ordinary spectral first moment is finite and obeys the same real-valued budget. -/
theorem vacuum_rawMean_budget (F : Fock K hbar) (hh : 0 ≤ hbar)
    (H : Harmonics) {η : ℝ} (hη : 0 < η) :
    let v := precursor F (axis H hη) (axis_valid H hη) (axis_unit H hη) F.o
    Integrable (id : ℝ → ℝ) (F.energy.law v) ∧ rawMean F.energy v ≤ 4 * hbar * η := by
  let p := F.energy.law (precursor F (axis H hη) (axis_valid H hη) (axis_unit H hη) F.o)
  change Integrable (id : ℝ → ℝ) p ∧ (∫ e, id e ∂p) ≤ 4 * hbar * η
  have hband : ∀ᵐ e ∂p, e ∈ Icc (2 * hbar * η) (4 * hbar * η) :=
    ae_iff.mpr (vacuum_energy_support F hh H hη)
  have hnn : 0 ≤ᵐ[p] (id : ℝ → ℝ) := hband.mono fun e he =>
    (show 0 ≤ 2 * hbar * η by positivity).trans he.1
  have hb := vacuum_energy_budget F hh H hη
  refine ⟨⟨measurable_id.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn measurable_id.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end Energy

/-- Inner edge of the precursor annulus in the actual momentum coordinates. -/
def lowerEdge (c : Constants) (R : ℝ) : ℝ := R ^ (-(4 / 5) : ℝ) / c.length

private theorem constants_length_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)

theorem lowerEdge_pos (c : Constants) {R : ℝ} (hR : 0 < R) : 0 < lowerEdge c R :=
  div_pos (Real.rpow_pos_of_pos hR _) (constants_length_pos c)

/-- The normalized axis on the prescribed annulus at radius `R`. -/
def datedAxis (c : Constants) (H : Harmonics) {R : ℝ} (hR : 0 < R) : Amp :=
  axis H (lowerEdge_pos c hR)

theorem datedAxis_support (c : Constants) (H : Harmonics) {R : ℝ} (hR : 0 < R) :
    Function.support (datedAxis c H hR) =
      {k : Space3 | R ^ (-(4 / 5) : ℝ) / c.length < ‖k‖ ∧
        ‖k‖ < 2 * (R ^ (-(4 / 5) : ℝ) / c.length)} :=
  axis_support H (lowerEdge_pos c hR)

/-- Uniform ordinary mean budget at the dated scale. -/
theorem dated_vacuum_rawMean_budget {c : Constants} {K : Hilbert} (F : Fock K c.hbar)
    (H : Harmonics) {R : ℝ} (hR : 0 < R) :
    let a := datedAxis c H hR
    let v := precursor F a (axis_valid H (lowerEdge_pos c hR))
      (axis_unit H (lowerEdge_pos c hR)) F.o
    Integrable (id : ℝ → ℝ) (F.energy.law v) ∧
      rawMean F.energy v ≤ (4 * c.hbar / c.length) * R ^ (-(4 / 5) : ℝ) := by
  have hbound : 4 * c.hbar * lowerEdge c R = (4 * c.hbar / c.length) * R ^ (-(4 / 5) : ℝ) := by
    unfold lowerEdge
    ring
  simpa only [datedAxis, hbound] using vacuum_rawMean_budget F c.quantum.le H (lowerEdge_pos c hR)

/-- The dimensionless mesh bound supplies the original-coordinate support separation. -/
theorem dated_restore_eventually (c : Constants) :
    ∀ᶠ R : ℝ in atTop, ∀ (hR : 0 < R) {x : Realized c} {F : Barrier} {s : Span F}
      {T a₀ a₁ : ℝ} {l : Catch s R T a₀ a₁} {H : Harmonics}
      (A : Shear c) (b : WhiteBasis) (W : Swap x H l),
      x.θ.boundary.cut.cut = A.cut →
      x.θ.boundary.cut.basis = Boson.frame b →
      (∀ n, x.θ.boundary.cut.joint n = (faceFockSectors x.F).joint b n) →
      W.P = ReceiptWhiteProjection.project l c H hR →
      (∀ j : Fin l.count, (s.edges (l.address j).1).B ≤ R ^ (1 / 8 : ℝ)) →
      ∀ v : x.H.E,
        let a := datedAxis c H hR
        let U := fieldPrecursor x a (axis_valid H (lowerEdge_pos c hR))
          (axis_unit H (lowerEdge_pos c hR))
        W.kit.split.left.pull (unitaryOp U) (W.finish true (U v)) = W.finish true v := by
  filter_upwards [ReceiptPrecursorPhase.separation_eventually c.length (constants_length_pos c)] with R hsep
  intro hR x F s T a₀ a₁ l H A b W hCut hBasis hJoint hP hedge v
  let δ := R ^ (-(7 / 8) : ℝ) / c.length
  obtain ⟨hδη, hη, hscale⟩ := hsep
  have hδ : length c R * δ = R ^ (1 / 8 : ℝ) := by
    unfold length δ
    calc
      _ = R * R ^ (-(7 / 8) : ℝ) := by field_simp [(constants_length_pos c).ne']
      _ = _ := by
        nth_rw 1 [← Real.rpow_one R]
        rw [← Real.rpow_add hR]
        congr 1
        norm_num
  exact ReceiptPrecursorPhase.physical_finish_restore_of_support A b hR W hCut hBasis hJoint hP
    _ (axis_valid H (lowerEdge_pos c hR)) (axis_unit H (lowerEdge_pos c hR))
    hδη hη hscale (fun j => hδ ▸ hedge j)
    (ae_of_all _ fun _ => axis_vanishes_below H (lowerEdge_pos c hR)) v

end QG.Scalar.Binding.ReceiptPrecursorAxis
