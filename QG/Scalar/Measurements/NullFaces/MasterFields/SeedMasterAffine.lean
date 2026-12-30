import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyAffine
import QG.Scalar.Measurements.NullFaces.Flux.FaceRadialHardy
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Uniform comparison of the marked affine and areal energies. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped ENNReal Interval Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private affine_hasDerivAt from QG.Scalar.Measurements.Stations.MarkedRadius

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label}

private theorem seedMasterAffine_image (D : Diamond e b z) :
    D.affine '' Ioo 0 D.rim = Ioo 0 D.B := by
  rw [D.affineClock.1.image_Ioo_of_strictMonoOn D.regular.2.2.2.2.2.1.le
    D.affineClock.2.1, D.ends.1, D.ends.2.1]

private theorem seedMasterAffine_lintegral (D : Diamond e b z)
    (hk : ∀ r ∈ Ioo 0 D.rim, 1 ≤ D.k (0,r)) (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioo 0 D.B, g t) =
      ∫⁻ r in Ioo 0 D.rim, ENNReal.ofReal (D.k (0,r)) * g (D.affine r) := by
  rw [← seedMasterAffine_image D,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun r hr => (affine_hasDerivAt D (Ioo_subset_Ioc_self hr)).hasDerivWithinAt)
      (D.affineClock.2.1.injOn.mono Ioo_subset_Icc_self)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [abs_of_nonneg (zero_le_one.trans (hk r hr))]

private theorem seedMasterAffine_deriv (D : Diamond e b z)
    (hk : ∀ r ∈ Ioo 0 D.rim, 1 ≤ D.k (0,r)) {F Y : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F 0 D.B)
    (hRead : EqOn Y (F ∘ D.affine) (Ioc 0 D.rim)) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 D.rim),
      deriv Y r = deriv F (D.affine r) * D.k (0,r) := by
  let bad := {t : ℝ | ¬ DifferentiableAt ℝ F t}
  have hmBad : MeasurableSet bad := (measurableSet_of_differentiableAt ℝ F).compl
  let g := bad.indicator (fun _ => (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hmBad
  have hzero : (∫⁻ t in Ioo 0 D.B, g t) = 0 := by
    apply (lintegral_eq_zero_iff hg).2
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hF.ae_differentiableAt]
      with t ht hd
    have ht' : t ∈ uIcc 0 D.B := by
      rw [uIcc_of_le D.regular.2.2.2.2.2.2.1.le]
      exact Ioo_subset_Icc_self ht
    exact indicator_of_notMem (show t ∉ bad from fun htBad => htBad (hd ht')) _
  have hcomp : AEMeasurable (fun r => g (D.affine r)) (volume.restrict (Ioo 0 D.rim)) :=
    hg.comp_aemeasurable
      ((D.affineClock.1.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo)
  have hzero' : (∫⁻ r in Ioo 0 D.rim, g (D.affine r)) = 0 := by
    apply le_antisymm _ bot_le
    change _ ≤ (0 : ℝ≥0∞)
    rw [← hzero, seedMasterAffine_lintegral D hk]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hk'' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (D.k (0,r)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hk r hr)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk'' (show 0 ≤ g (D.affine r) from bot_le)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, (lintegral_eq_zero_iff' hcomp).1 hzero']
    with r hr hGood
  have hd : DifferentiableAt ℝ F (D.affine r) := by
    by_contra hn
    have hOne : g (D.affine r) = 1 := indicator_of_mem hn _
    exact one_ne_zero (hOne.symm.trans hGood)
  have heq : (F ∘ D.affine) =ᶠ[𝓝 r] Y := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact (hRead (Ioo_subset_Ioc_self hs)).symm
  exact ((hd.hasDerivAt.comp r (affine_hasDerivAt D (Ioo_subset_Ioc_self hr))).congr_of_eventuallyEq heq.symm).deriv

/-- On the physical cut, Lebesgue areal energy with the unit term lies
between the canonical affine energy and `(K² + 4 B²)` times it.
The weight `a` is any nonnegative angular weight. -/
theorem seedMaster_affineEnergy (D : Diamond e b z)
    {F Y d : ℝ → ℝ} {a K : ℝ} (ha : 0 ≤ a)
    (hk : ∀ r ∈ Ioc 0 D.rim, 1 ≤ D.k (0,r) ∧ D.k (0,r) ≤ K)
    (hClock : ∀ r ∈ Ioc 0 D.rim, r ≤ D.affine r ∧ D.affine r ≤ K*r)
    (hd : ∀ r ∈ Ioc 0 D.rim, 1 ≤ d r ∧ d r ≤ K)
    (hF : AbsolutelyContinuousOnInterval F 0 D.B) (hF₀ : F 0 = 0)
    (hFm : Measurable F)
    (hRead : EqOn Y (F ∘ D.affine) (Ioc 0 D.rim)) :
    let E := ∫⁻ t in Ioo 0 D.B, ENNReal.ofReal ((deriv F t)^2 + a*(F t/t)^2)
    let Eᵣ := ∫⁻ r in Ioo 0 D.rim, ENNReal.ofReal
      (d r * (deriv Y r)^2 + (1+a*D.k (0,r)/r^2)*(Y r)^2)
    E ≤ Eᵣ ∧ Eᵣ ≤ ENNReal.ofReal (K^2 + 4*D.B^2) * E := by
  let g (t : ℝ) := (deriv F t)^2 + a*(F t/t)^2
  let G (r : ℝ) := d r * (deriv Y r)^2 + (1+a*D.k (0,r)/r^2)*(Y r)^2
  let E := ∫⁻ t in Ioo 0 D.B, ENNReal.ofReal (g t)
  let Eᵣ := ∫⁻ r in Ioo 0 D.rim, ENNReal.ofReal (G r)
  change E ≤ Eᵣ ∧ Eᵣ ≤ _
  have hg (t : ℝ) : 0 ≤ g t := by unfold g; positivity
  have hgMeas : Measurable g :=
    ((measurable_deriv F).pow_const 2).add
      (measurable_const.mul ((hFm.div measurable_id).pow_const 2))
  have hb : 0 < D.B := D.regular.2.2.2.2.2.2.1
  have hPos : (∫⁻ t in Ioo 0 D.B, ENNReal.ofReal ((F t)^2)) ≤
      ENNReal.ofReal (4*D.B^2) * E := calc
    _ ≤ ∫⁻ t in Ioo 0 D.B, ENNReal.ofReal (D.B^2 * (F t/t)^2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      apply ENNReal.ofReal_le_ofReal
      calc
        (F t)^2 = t^2 * (F t/t)^2 := by field_simp [ht.1.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2.le 2) (sq_nonneg _)
    _ = ENNReal.ofReal (D.B^2) * (∫⁻ t in Ioo 0 D.B, ENNReal.ofReal ((F t/t)^2)) := by
      simp_rw [ENNReal.ofReal_mul (sq_nonneg D.B)]
      exact lintegral_const_mul _ ((hFm.div measurable_id).pow_const 2).ennreal_ofReal
    _ ≤ ENNReal.ofReal (D.B^2) * (4 * ∫⁻ t in Ioo 0 D.B, ENNReal.ofReal ((deriv F t)^2)) :=
      mul_le_mul_of_nonneg_left (faceRadial_hardy hb hF hF₀ hFm) bot_le
    _ ≤ ENNReal.ofReal (4*D.B^2) * E := by
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (D.B^2)) 4,
        show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_left (lintegral_mono fun t => ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right (mul_nonneg ha (sq_nonneg _)))) bot_le
  have hk' r (hr : r ∈ Ioo 0 D.rim) := (hk r (Ioo_subset_Ioc_self hr)).1
  have hRows : ∀ᵐ r ∂volume.restrict (Ioo 0 D.rim),
      D.k (0,r) * g (D.affine r) ≤ G r ∧
        G r ≤ D.k (0,r) * (K^2 * g (D.affine r) + (F (D.affine r))^2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, seedMasterAffine_deriv D hk' hF hRead]
      with r hr hDer
    have hr' := Ioo_subset_Ioc_self hr
    have hRead' : Y r = F (D.affine r) := hRead hr'
    obtain ⟨hk₁, hk₂⟩ := hk r hr'
    obtain ⟨hd₁, hd₂⟩ := hd r hr'
    obtain ⟨ht₁, ht₂⟩ := hClock r hr'
    let k := D.k (0,r)
    let t := D.affine r
    let x := deriv F t
    let y := F t
    have hK : 0 ≤ K := zero_le_one.trans (hk₁.trans hk₂)
    have hk₀ : 0 ≤ k := zero_le_one.trans hk₁
    have ht₀ : 0 < t := hr.1.trans_le ht₁
    have hDerivLower : k * x^2 ≤ d r * (x*k)^2 := by
      have hh : 1 ≤ d r * k := by
        simpa only [one_mul] using mul_le_mul hd₁ hk₁ zero_le_one
          (zero_le_one.trans hd₁)
      nlinarith [mul_le_mul_of_nonneg_right hh (mul_nonneg hk₀ (sq_nonneg x))]
    have hDerivUpper : d r * (x*k)^2 ≤ k * (K^2*x^2) := by
      have hh : d r * k ≤ K^2 := by
        simpa only [pow_two] using mul_le_mul hd₂ hk₂ hk₀ hK
      nlinarith [mul_le_mul_of_nonneg_right hh (mul_nonneg hk₀ (sq_nonneg x))]
    have hAngularLower : k * (a*(y/t)^2) ≤ (a*k/r^2)*y^2 := by
      rw [div_pow]
      have hh : a*k*y^2/t^2 ≤ a*k*y^2/r^2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hr.1)
          (pow_le_pow_left₀ hr.1.le ht₁ 2)
      convert hh using 1 <;> ring
    have hAngularUpper : (a*k/r^2)*y^2 ≤ k * (K^2 * (a*(y/t)^2)) := by
      rw [div_pow]
      have hh : t^2 ≤ (K*r)^2 := pow_le_pow_left₀ ht₀.le ht₂ 2
      rw [mul_pow] at hh
      have h : (a*k*y^2) * (t^2/r^2) ≤ (a*k*y^2) * K^2 :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos hr.1)).2 hh)
          (by positivity)
      calc
        (a*k/r^2)*y^2 = ((a*k*y^2)*(t^2/r^2))/t^2 := by
          field_simp [hr.1.ne', ht₀.ne']
        _ ≤ ((a*k*y^2)*K^2)/t^2 := div_le_div_of_nonneg_right h (sq_nonneg _)
        _ = k * (K^2 * (a*(y^2/t^2))) := by ring
    have hY : y^2 ≤ k*y^2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hk₁ (sq_nonneg y)
    unfold g G
    rw [hDer, hRead']
    change k*(x^2+a*(y/t)^2) ≤ d r*(x*k)^2+(1+a*k/r^2)*y^2 ∧ _
    constructor
    · nlinarith [sq_nonneg y]
    · change d r*(x*k)^2+(1+a*k/r^2)*y^2 ≤ k*(K^2*(x^2+a*(y/t)^2)+y^2)
      nlinarith
  constructor
  · rw [show E = _ from seedMasterAffine_lintegral D hk' _]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hRows] with r hr hrow
    rw [← ENNReal.ofReal_mul (zero_le_one.trans (hk' r hr))]
    exact ENNReal.ofReal_le_ofReal hrow.1
  calc
    Eᵣ ≤ ∫⁻ t in Ioo 0 D.B, ENNReal.ofReal (K^2 * g t + (F t)^2) := by
      rw [seedMasterAffine_lintegral D hk']
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hRows] with r hr hrow
      rw [← ENNReal.ofReal_mul (zero_le_one.trans (hk' r hr))]
      exact ENNReal.ofReal_le_ofReal hrow.2
    _ = ENNReal.ofReal (K^2) * E + ∫⁻ t in Ioo 0 D.B, ENNReal.ofReal ((F t)^2) := by
      simp_rw [ENNReal.ofReal_add (mul_nonneg (sq_nonneg K) (hg _)) (sq_nonneg _),
        ENNReal.ofReal_mul (sq_nonneg K)]
      have hScaled : Measurable (fun t => ENNReal.ofReal (K^2) * ENNReal.ofReal (g t)) :=
        measurable_const.mul hgMeas.ennreal_ofReal
      rw [lintegral_add_left hScaled, lintegral_const_mul _ hgMeas.ennreal_ofReal]
    _ ≤ _ := by
      rw [ENNReal.ofReal_add (sq_nonneg K) (by positivity), add_mul]
      exact add_le_add_right hPos _

/-- Finite canonical energy gives an integrable areal energy density and
the same comparisons for real-valued Lebesgue integrals. -/
theorem seedMaster_affineEnergy_integral (D : Diamond e b z)
    {F Y d : ℝ → ℝ} {a K : ℝ} (ha : 0 ≤ a)
    (hk : ∀ r ∈ Ioc 0 D.rim, 1 ≤ D.k (0,r) ∧ D.k (0,r) ≤ K)
    (hClock : ∀ r ∈ Ioc 0 D.rim, r ≤ D.affine r ∧ D.affine r ≤ K*r)
    (hd : ∀ r ∈ Ioc 0 D.rim, 1 ≤ d r ∧ d r ≤ K)
    (hdm : AEMeasurable d (volume.restrict (Ioo 0 D.rim)))
    (hF : AbsolutelyContinuousOnInterval F 0 D.B) (hF₀ : F 0 = 0)
    (hFm : Measurable F)
    (hRead : EqOn Y (F ∘ D.affine) (Ioc 0 D.rim))
    (hFin : (∫⁻ t in Ioo 0 D.B, ENNReal.ofReal ((deriv F t)^2 + a*(F t/t)^2)) < ⊤) :
    let g (t : ℝ) := (deriv F t)^2 + a*(F t/t)^2
    let G (r : ℝ) := d r * (deriv Y r)^2 + (1+a*D.k (0,r)/r^2)*(Y r)^2
    IntegrableOn G (Ioo 0 D.rim) ∧
      (∫ t in Ioo 0 D.B, g t) ≤ (∫ r in Ioo 0 D.rim, G r) ∧
      (∫ r in Ioo 0 D.rim, G r) ≤ (K^2 + 4*D.B^2) * (∫ t in Ioo 0 D.B, g t) := by
  intro g G
  have hg : 0 ≤ᵐ[volume.restrict (Ioo 0 D.B)] g :=
    Eventually.of_forall fun t => by dsimp [g]; positivity
  have hgm : Measurable g :=
    ((measurable_deriv F).pow_const 2).add
      (measurable_const.mul ((hFm.div measurable_id).pow_const 2))
  have hY : AEMeasurable Y (volume.restrict (Ioo 0 D.rim)) := by
    refine (hFm.comp_aemeasurable
      ((D.affineClock.1.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (hRead (Ioo_subset_Ioc_self hr)).symm
  have hkCont : ContinuousOn (fun r : ℝ => D.k (0,r)) (Ioo 0 D.rim) :=
    (D.chart.2.2.1 1).2.1.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hr => D.chart.2.1 (Ioo_subset_Ioc_self hr))
  have hkm : AEMeasurable (fun r : ℝ => D.k (0,r)) (volume.restrict (Ioo 0 D.rim)) :=
    hkCont.aemeasurable measurableSet_Ioo
  have hGm : AEMeasurable G (volume.restrict (Ioo 0 D.rim)) :=
    (hdm.mul ((measurable_deriv Y).aemeasurable.pow_const 2)).add
      ((aemeasurable_const.add
        ((aemeasurable_const.mul hkm).div ((measurable_id.pow_const 2).aemeasurable))).mul
          (hY.pow_const 2))
  have hG : 0 ≤ᵐ[volume.restrict (Ioo 0 D.rim)] G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hd₀ : 0 ≤ d r := zero_le_one.trans (hd r (Ioo_subset_Ioc_self hr)).1
    have hk₀ : 0 ≤ D.k (0,r) := zero_le_one.trans (hk r (Ioo_subset_Ioc_self hr)).1
    dsimp [G]
    positivity
  obtain ⟨hl, hu⟩ := seedMaster_affineEnergy D ha hk hClock hd hF hF₀ hFm hRead
  have hBound := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := K^2 + 4*D.B^2)) hFin
  have hTot := hu.trans_lt hBound
  refine ⟨⟨hGm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hG).2 hTot⟩, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae hG hGm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hg hgm.aestronglyMeasurable]
    exact ENNReal.toReal_mono hTot.ne hl
  · rw [integral_eq_lintegral_of_nonneg_ae hG hGm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hg hgm.aestronglyMeasurable,
      ← ENNReal.toReal_ofReal (show 0 ≤ K^2 + 4*D.B^2 by positivity), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono hBound.ne hu

end QG.Scalar.Measurements.Stations
