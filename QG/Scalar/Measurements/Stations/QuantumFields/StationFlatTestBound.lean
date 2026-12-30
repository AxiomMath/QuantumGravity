import QG.Scalar.Measurements.NullFaces.Flux.FaceHalfDensity

/-! Extension of the finite smooth flux estimate to the flat energy domain. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal Interval Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null

open private modeEnergy smoothList_finite from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore
open private radialDerivative_le_energy from QG.Scalar.Measurements.NullFaces.Flux.FaceWardDensity

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem stationFlat_mode_bound {B : ℝ} (hb : 0 < B)
    {F : Profile} (hF : energyDomain false B F) (j : ModeIndex) {t : ℝ} (ht : t ∈ Ioc 0 B) :
    |F j t| ≤ Real.sqrt B * ‖faceEnergy hF‖ := by
  have hE : (∫⁻ x in Ioo 0 B, ENNReal.ofReal (deriv (F j) x ^ 2)) ≤ energyForm false B F :=
    (radialDerivative_le_energy (positive := false) j).trans
      (ENNReal.le_tsum (f := modeEnergy false B F) j)
  let μ := (volume : Measure ℝ).restrict (Ioo 0 t)
  let : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hμ : μ ≤ (volume : Measure ℝ).restrict (Ioo 0 B) :=
    Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl
  have hLp : MemLp (deriv (F j)) 2 μ :=
    (faceSquare_memLp (measurable_deriv _) (hE.trans_lt hF.2.2)).mono_measure hμ
  have hConst : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have hVol : μ.real univ = t := by
    rw [Measure.real, Measure.restrict_apply_univ]
    exact (Real.volume_real_Ioo_of_le ht.1.le).trans (sub_zero t)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := fun x => |deriv (F j) x|)
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => abs_nonneg _)
    hConst (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hLp.norm)
  have hAbs : (∫ x, |deriv (F j) x| ∂μ) ≤
      Real.sqrt t * Real.sqrt (∫ x, deriv (F j) x ^ 2 ∂μ) := by
    simpa only [one_mul, Real.rpow_two, ← Real.sqrt_eq_rpow, integral_const, smul_eq_mul, mul_one,
      sq_abs, one_pow, hVol] using hCS
  have hSq : (∫ x, deriv (F j) x ^ 2 ∂μ) ≤ ‖faceEnergy hF‖ ^ 2 := by
    rw [faceEnergy_norm_sq,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
        ((measurable_deriv (F j)).pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_mono hF.2.2.ne ((lintegral_mono' hμ le_rfl).trans hE)
  have hIncl : uIcc 0 t ⊆ uIcc 0 B := by
    rw [uIcc_of_le ht.1.le,uIcc_of_le hb.le]
    exact Icc_subset_Icc le_rfl ht.2
  have hFTC := ((hF.2.1 j).mono hIncl).integral_deriv_eq_sub
  rw [(hF.1.1 j).2 0 (by simp),sub_zero,intervalIntegral.integral_of_le ht.1.le,
    integral_Ioc_eq_integral_Ioo] at hFTC
  rw [← hFTC]
  refine abs_integral_le_integral_abs.trans (hAbs.trans ?_)
  rw [← Real.sqrt_sq (norm_nonneg (faceEnergy hF))]
  exact mul_le_mul (Real.sqrt_le_sqrt ht.2) (Real.sqrt_le_sqrt hSq) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

private theorem stationFlat_mode_pairing {B : ℝ} (hb : 0 < B)
    {d : ℝ → ℝ} (hd : IntegrableOn d (Ioc 0 B))
    {F : Profile} (hF : energyDomain false B F) (j : ModeIndex) :
    IntegrableOn (fun t => d t * F j t) (Ioc 0 B) ∧
    |∫ t in Ioc 0 B, d t * F j t| ≤
      (Real.sqrt B * ∫ t in Ioc 0 B, |d t|) * ‖faceEnergy hF‖ := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 B)
  let M := Real.sqrt B * ‖faceEnergy hF‖
  have hBound : ∀ᵐ t ∂μ, |F j t| ≤ M :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => stationFlat_mode_bound hb hF j ht
  have hi : Integrable (fun t => d t * F j t) μ :=
    hd.mul_bdd (hF.1.1 j).1.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hBound)
  refine ⟨hi,abs_integral_le_integral_abs.trans ?_⟩
  calc
    _ ≤ ∫ t, |d t| * M ∂μ :=
      integral_mono_ae (by simpa only [Real.norm_eq_abs] using hi.norm)
        ((show Integrable d μ from hd).abs.mul_const M)
        (hBound.mono fun t ht => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg _))
    _ = _ := by rw [integral_mul_const]; dsimp [M]; ring

private theorem stationFlat_smooth_truncation {B : ℝ} (hb : 0 < B)
    (s : Finset ModeIndex) {G : Profile} (hG : smoothList G (Ioo 0 B)) :
    let T : Profile := fun j => if j ∈ s then G j else 0
    smoothList T (Ioo 0 B) ∧ Function.support T ⊆ ↑s ∧ halfNorm T ≤ halfNorm G := by
  intro T
  have hZero (j : ModeIndex) (hj : j ∉ s) : T j = 0 := ite_eq_right hj
  have hSmooth (j : ModeIndex) : ContDiff ℝ ∞ (T j) := by
    by_cases hj : j ∈ s
    · simpa only [T,ite_eq_left hj] using contDiff_infty.mpr (hG.2.1 j)
    · rw [hZero j hj]
      exact contDiff_const
  have hSupp (j : ModeIndex) : tsupport (T j) ⊆ Ioo 0 B := by
    obtain ⟨K,_,hK,hsub⟩ := hG.1
    by_cases hj : j ∈ s
    · simpa only [T,ite_eq_left hj] using (hsub j).trans hK
    · simp [hZero j hj]
  refine ⟨smoothList_finite s hZero hSmooth hSupp,
    fun j hj => by_contra fun hn => hj (hZero j hn),?_⟩
  have hSq : halfSq T ≤ halfSq G := by
    unfold halfSq
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply ENNReal.tsum_le_tsum
    intro j
    by_cases hj : j ∈ s
    · simp only [T,ite_eq_left hj,le_refl]
    · simp [hZero j hj]
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono (faceEnergyDomain_smooth (positive := false) hb hG).1.2.1.ne hSq)

/-- Approximate in the full flat energy with explicit finite angular supports. -/
theorem stationFlat_core_approx {B : ℝ} (hb : 0 < B)
    {F : Profile} (hF : energyDomain false B F) :
    ∃ (G : ℕ → Profile) (s : ℕ → Finset ModeIndex) (hG : ∀ n, smoothList (G n) (Ioo 0 B)),
      (∀ n, Function.support (G n) ⊆ ↑(s n)) ∧
      Tendsto (fun n => faceEnergy (faceEnergyDomain_smooth (positive := false) hb (hG n)))
        atTop (𝓝 (faceEnergy hF)) := by
  have hApprox (n : ℕ) := faceEnergy_core hb hF.1.1 hF.2.1 hF.2.2
    (ε := (1/((n:ℝ)+1))^2) (by positivity)
  choose G hFin hG hGE using hApprox
  have hDom (n : ℕ) : energyDomain false B (G n) := faceEnergyDomain_smooth hb (hG n)
  have hEnergy : Tendsto (fun n => faceEnergy (hDom n)) atTop (𝓝 (faceEnergy hF)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    apply le_of_sq_le_sq _ (by positivity)
    rw [dist_comm,faceEnergy_dist_sq hb]
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hGE n).le
  exact ⟨G,fun n => (hFin n).toFinset,hG,fun n => by simp,hEnergy⟩

/-- A uniform estimate on the finite smooth tests controls the modal
pairing of every profile in the flat energy domain whenever the series
of integrals on the marked segment has a sum. -/
theorem stationFlat_flux_bound {B C : ℝ} (hb : 0 < B) (hc : 0 ≤ C) {δ : Profile}
    (hδ : ∀ j, IntegrableOn (δ j) (Ioc 0 B))
    (htest : ∀ (s : Finset ModeIndex) (G : Profile),
      smoothList G (Ioo 0 B) → Function.support G ⊆ ↑s →
      |∑ j ∈ s, ∫ t in Ioc 0 B, δ j t * G j t| ≤ C * halfNorm G)
    {F : Profile} (hF : energyDomain false B F)
    {a : ℝ} (ha : HasSum (fun j => ∫ t in Ioc 0 B, δ j t * F j t) a) :
    |a| ≤ C * halfNorm F := by
  obtain ⟨G,_,hG,_,hEnergy⟩ := stationFlat_core_approx hb hF
  have hDom (n : ℕ) : energyDomain false B (G n) := faceEnergyDomain_smooth hb (hG n)
  have hHalf : Tendsto (fun n => halfNorm (G n)) atTop (𝓝 (halfNorm F)) := by
    simpa only [faceHalf_norm] using (faceHalf_of_energy_tendsto hb hF hDom hEnergy).norm
  let p (H : Profile) (j : ModeIndex) : ℝ := ∫ t in Ioc 0 B, δ j t * H j t
  have hMode (j : ModeIndex) : Tendsto (fun n => p (G n) j) atTop (𝓝 (p F j)) := by
    rw [tendsto_iff_dist_tendsto_zero] at hEnergy ⊢
    let d := Real.sqrt B * ∫ t in Ioc 0 B, |δ j t|
    apply squeeze_zero (fun _ => dist_nonneg) _
      (show Tendsto (fun n => d * dist (faceEnergy (hDom n)) (faceEnergy hF)) atTop (𝓝 0) by
        simpa only [mul_zero] using hEnergy.const_mul d)
    intro n
    have hSub : p (G n) j - p F j = p (G n - F) j := by
      unfold p
      rw [← integral_sub (stationFlat_mode_pairing hb (hδ j) (hDom n) j).1
        (stationFlat_mode_pairing hb (hδ j) hF j).1]
      simp only [Pi.sub_apply,mul_sub]
    rw [dist_eq_norm,Real.norm_eq_abs,hSub,dist_eq_norm,← faceEnergy_sub_eq hb]
    exact (stationFlat_mode_pairing hb (hδ j) (faceEnergy_sub hb (hDom n) hF) j).2
  have hPartial (s : Finset ModeIndex) : |∑ j ∈ s, p F j| ≤ C * halfNorm F := by
    refine le_of_tendsto_of_tendsto'
      (tendsto_finsetSum s (fun j _ => hMode j)).abs (hHalf.const_mul C) ?_
    intro n
    let T : Profile := fun j => if j ∈ s then G n j else 0
    obtain ⟨hT,hSupp,hNorm⟩ := stationFlat_smooth_truncation hb s (hG n)
    have hSum : ∑ j ∈ s, p (G n) j = ∑ j ∈ s, p T j :=
      Finset.sum_congr rfl fun j hj => by simp only [p,T,ite_eq_left hj]
    rw [hSum]
    exact (htest s T hT hSupp).trans (mul_le_mul_of_nonneg_left hNorm hc)
  exact le_of_tendsto' ha.abs hPartial

end QG.Scalar.Measurements.Stations
