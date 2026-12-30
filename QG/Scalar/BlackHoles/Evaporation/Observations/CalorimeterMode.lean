import QG.ScalarModel.BlackHoles.Calorimeter
import QG.Scalar.BlackHoles.Evaporation.Observations.EarGram
import QG.Boson.AmpSpace

/-! The positive-frequency row representing the calorimeter reading. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal Topology

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Boson

local instance calorimeterSolidFinite : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

private theorem calorimeter_length_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)

/-- The conjugate of the negative-sign Fourier kernel, including the
square root of the frequency and the full spectral mask. -/
def calorimeterWave (I : Set ℝ) (t : ℝ) : Wave :=
  I.indicator fun h => (Real.sqrt h : ℂ) * cis (t * h) / Real.sqrt (2 * Real.pi)

/-- The physical one-particle mode on the selected angular row. -/
def calorimeterMode (c : Constants) (H : Harmonics) (i : ModeIndex) (I : Set ℝ)
    (t : ℝ) : Amp :=
  dilate c.length (mode H i (calorimeterWave I t))

private theorem calorimeterWave_measurable {I : Set ℝ} (hI : IsCompact I) (t : ℝ) :
    Measurable (calorimeterWave I t) := by
  apply Measurable.indicator _ hI.isClosed.measurableSet
  unfold cis
  fun_prop

private theorem calorimeterWave_norm (I : Set ℝ) (t h : ℝ) (hh : h ∈ I) :
    ‖calorimeterWave I t h‖ = Real.sqrt h / Real.sqrt (2 * Real.pi) := by
  rw [calorimeterWave, indicator_of_mem hh, norm_div, norm_mul,
    show ‖cis (t * h)‖ = 1 from Complex.norm_exp_I_mul_ofReal _, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

private theorem calorimeterWave_mode_valid (H : Harmonics) (i : ModeIndex)
    {I : Set ℝ} (hI : IsCompact I) (hpos : I ⊆ Ioi 0) (t : ℝ) :
    Amplitude (mode H i (calorimeterWave I t)) := by
  obtain ⟨K, hK, hIK, hKpos⟩ := exists_compact_between hI isOpen_Ioi hpos
  obtain ⟨χ, hχ, _, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior hI.isClosed hIK
  have hSupp : tsupport χ ⊆ K := by
    rw [tsupport, hsupp]
    exact closure_minimal interior_subset hK.isClosed
  let f : Wave := fun h => χ h
  have hfSupp : tsupport f ⊆ tsupport χ := by
    apply closure_mono
    intro h hh hz
    apply hh
    simp [f, hz]
  have hf : positiveBand f := ⟨fun m => Complex.ofRealCLM.contDiff.comp
    (hχ.of_le (by simp)), hK.of_isClosed_subset isClosed_closure (hfSupp.trans hSupp),
    hfSupp.trans (hSupp.trans hKpos)⟩
  have hv := positiveBand_mode_valid H i hf
  let w (k : Space3) := calorimeterWave I t ‖k‖
  have he (k : Space3) (a : Component) :
      mode H i (calorimeterWave I t) k a = w k * mode H i f k a := by
    by_cases hk : ‖k‖ ∈ I
    · have hc : f ‖k‖ = 1 := by simp [f, (hone ‖k‖).mp hk]
      simp only [mode, hc, one_mul, w]
      ring
    · simp [mode, w, calorimeterWave, indicator_of_notMem hk]
  have hw : Measurable w := (calorimeterWave_measurable hI t).comp continuous_norm.measurable
  obtain ⟨R, hR⟩ := hI.isBounded.subset_closedBall 0
  have hBound : ∀ k, ‖w k‖ ≤ Real.sqrt R / Real.sqrt (2 * Real.pi) := by
    intro k
    by_cases hk : ‖k‖ ∈ I
    · change ‖calorimeterWave I t ‖k‖‖ ≤ _
      rw [calorimeterWave_norm I t _ hk]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply Real.sqrt_le_sqrt
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg k)]
        using hR hk
    · simp only [w, calorimeterWave, indicator_of_notMem hk, norm_zero]
      positivity
  have hTop : MemLp w ∞ volume := memLp_top_of_bound hw.aestronglyMeasurable _ (.of_forall hBound)
  refine ⟨fun a => ?_, ?_⟩
  · simp only [he]
    change MemLp (w * fun k => mode H i f k a) 2 volume
    exact hTop.mul (hv.1 a)
  · filter_upwards [hv.2] with k hk
    obtain ⟨hs, ht, hp⟩ := hk
    simp only [Screen, he]
    refine ⟨fun a b => by rw [hs a b], by rw [← Finset.mul_sum, ht, mul_zero], fun b => ?_⟩
    simp_rw [mul_left_comm _ (w k), ← Finset.mul_sum, hp b, mul_zero]

/-- A compact positive mask gives a screened, square-integrable mode. -/
theorem calorimeterMode_valid (c : Constants) (H : Harmonics) (i : ModeIndex)
    {I : Set ℝ} (hI : IsCompact I) (hpos : I ⊆ Ioi 0) (t : ℝ) :
    Amplitude (calorimeterMode c H i I t) :=
  dilate_valid (calorimeter_length_pos c) (calorimeterWave_mode_valid H i hI hpos t)

private theorem calorimeter_conj_cis (x : ℝ) : conj (cis x) = cis (-x) := by
  simp only [cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg, neg_mul, mul_neg]

private theorem calorimeter_mode_polar (H : Harmonics) (i : ModeIndex) (f : Wave)
    (n : Angle) (r : Ioi (0 : ℝ)) (a : Component) :
    mode H i f (r.val • n.val) a = f r.val * angularFiber H i n.val a / r.val := by
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hr : ‖r.val • n.val‖ = r.val := by
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg r.property.le]
  rw [mode, hr, inv_smul_smul₀ r.property.ne']

/-- The radius integral for the pairing against an arbitrary valid amplitude. -/
private theorem calorimeter_mode_pair (H : Harmonics) (i : ModeIndex) {f : Wave} {g : Amp}
    (hf : Amplitude (mode H i f)) (hg : Amplitude g) :
    pairAmp (mode H i f) g =
      ∫ r in Ioi (0 : ℝ), conj (f r) * r *
        (∫ n : Angle, ∑ a, angularFiber H i n.val a * g (r • n.val) a ∂solid) := by
  let C : Set Space3 := {0}ᶜ
  let T := homeomorphUnitSphereProd Space3
  let D (k : Space3) := ∑ a, conj (mode H i f k a) * g k a
  let P (p : Angle × Ioi (0 : ℝ)) := D (p.2.val • p.1.val)
  let ν := Measure.volumeIoiPow 2
  have hC : MeasurableSet C := (measurableSet_singleton _).compl
  have hdim : Module.finrank ℝ Space3 - 1 = 2 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2
    rw [finrank_euclideanSpace_fin]
  have hT : MeasurePreserving T ((volume : Measure Space3).comap ((↑) : C → Space3))
      (solid.prod ν) := by
    rw [show ν = Measure.volumeIoiPow 2 from rfl, ← hdim]
    exact (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hD : Integrable D := by
    apply integrable_finsetSum
    intro a _
    exact (hf.1 a).star.integrable_mul (hg.1 a)
  have hChart (k : C) : D k.val = P (T k) := by
    have h := homeomorphUnitSphereProd_symm_apply_coe Space3 (T k)
    rw [T.symm_apply_apply] at h
    exact congrArg D h
  have hP : Integrable P (solid.prod ν) := by
    apply (hT.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp
    have hSub : Integrable (fun k : C => D k.val) (volume.comap ((↑) : C → Space3)) := by
      change Integrable (D ∘ ((↑) : C → Space3)) _
      rw [← (MeasurableEmbedding.subtype_coe hC).integrable_map_iff,
        map_comap_subtype_coe hC]
      exact hD.integrableOn
    convert hSub using 1
    exact funext fun k => (hChart k).symm
  change (∫ k, D k) = _
  calc
    _ = ∫ k : C, D k.val ∂(volume.comap ((↑) : C → Space3)) := by
      rw [integral_subtype_comap hC D, restrict_compl_singleton]
    _ = ∫ p, P p ∂(solid.prod ν) := by
      rw [← hT.integral_comp (Homeomorph.measurableEmbedding _) _]
      apply integral_congr_ae
      exact .of_forall hChart
    _ = ∫ r : Ioi (0 : ℝ), (conj (f r.val) / r.val) *
        (∫ n : Angle, ∑ a, angularFiber H i n.val a * g (r.val • n.val) a ∂solid) ∂ν := by
      rw [integral_prod_symm _ hP]
      apply integral_congr_ae
      refine .of_forall fun r => ?_
      dsimp only
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine .of_forall fun n => ?_
      simp only [P, D, calorimeter_mode_polar, map_div₀, map_mul, Complex.conj_ofReal,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by
      have hm : Measurable (fun r : Ioi (0 : ℝ) => Real.toNNReal (r.val ^ 2)) :=
        (measurable_subtype_coe.pow_const _).real_toNNReal
      simp only [ν, Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul hm]
      rw [integral_subtype_comap measurableSet_Ioi (fun r : ℝ => Real.toNNReal (r ^ 2) •
        ((conj (f r) / r) *
          (∫ n : Angle, ∑ a, angularFiber H i n.val a * g (r • n.val) a ∂solid)))]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < r from hr).ne'
      simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), Complex.real_smul,
        Complex.ofReal_pow]
      field_simp [hr0]

/-- The literal phase-axis reading pairs the calorimeter mode against the
physical input amplitude. -/
theorem phAxis_eq_pairAmp_calorimeterMode (c : Constants) (H : Harmonics) (i : ModeIndex)
    {I : Set ℝ} (hI : IsCompact I) (hpos : I ⊆ Ioi 0) {g : Amp} (hg : Amplitude g)
    (t : ℝ) : phAxis c H i I g t = pairAmp (calorimeterMode c H i I t) g := by
  have hL := calorimeter_length_pos c
  conv_rhs =>
    rw [calorimeterMode, ← dilate_inverse hL g, dilate_pair hL,
      calorimeter_mode_pair H i (calorimeterWave_mode_valid H i hI hpos t)
        (dilate_valid (inv_pos.mpr hL) hg)]
  rw [phAxis, Driven.Bplus, ← integral_div]
  have he (r : ℝ) : (cis (-t * r) *
      (if r ∈ I then (Real.sqrt r : ℂ) * radial c H g i r else 0)) /
      (Real.sqrt (2 * Real.pi) : ℂ) = (Ioi (0 : ℝ)).indicator
        (fun r => conj (calorimeterWave I t r) * r *
          (∫ n : Angle, ∑ a, angularFiber H i n.val a * dilate c.length⁻¹ g (r • n.val) a ∂solid)) r := by
    by_cases hr : r ∈ I
    · rw [ite_eq_left hr, indicator_of_mem (hpos hr), calorimeterWave, indicator_of_mem hr]
      simp only [map_div₀, map_mul, Complex.conj_ofReal, calorimeter_conj_cis, neg_mul]
      have hAng : (∫ n : Angle, ∑ a, angularFiber H i n.val a *
          dilate c.length⁻¹ g (r • n.val) a ∂solid) =
        ((c.length ^ (3 / 2 : ℝ) : ℝ) : ℂ)⁻¹ *
          (∫ n : Angle, ∑ a, angularFiber H i n.val a * g ((r / c.length) • n.val) a ∂solid) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        refine .of_forall fun n => ?_
        simp only [dilate, smul_smul, mul_comm c.length⁻¹ r, ← div_eq_mul_inv,
          Real.inv_rpow hL.le, Complex.ofReal_inv, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      have hpow : (c.length : ℂ) ^ (3 / 2 : ℝ) = ((c.length ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
        let L : ℝ≥0 := ⟨c.length, hL.le⟩
        change (algebraMap ℝ≥0 ℂ L) ^ (3 / 2 : ℝ) = _
        rw [CFC.rpow_algebraMap]
        change Complex.ofReal (↑(L ^ (3 / 2 : ℝ))) = _
        rw [NNReal.coe_rpow]
        rfl
      rw [hAng, radial, hpow]
      ring
    · by_cases hp : r ∈ Ioi (0 : ℝ)
      · simp [hr, hp, calorimeterWave]
      · simp [hr, hp]
  rw [show (fun r => _) = _ from funext he, integral_indicator measurableSet_Ioi]

private theorem calorimeterMode_pair (c : Constants) (H : Harmonics) (i : ModeIndex)
    {I : Set ℝ} (hpos : I ⊆ Ioi 0) (s t : ℝ) :
    pairAmp (calorimeterMode c H i I s) (calorimeterMode c H i I t) =
      ∫ h in I, conj (calorimeterWave I s h) * calorimeterWave I t h := by
  rw [calorimeterMode, calorimeterMode, dilate_pair (calorimeter_length_pos c), mode_pair,
    ite_eq_left rfl, waveGram]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hpos
  intro h hh
  simp [calorimeterWave, indicator_of_notMem hh.2]

private theorem calorimeterWave_norm_sq (I : Set ℝ) (t h : ℝ) (hh : h ∈ I)
    (hp : 0 ≤ h) : ‖calorimeterWave I t h‖ ^ 2 = h / (2 * Real.pi) := by
  rw [calorimeterWave_norm I t h hh, div_pow, Real.sq_sqrt hp, Real.sq_sqrt (by positivity)]

/-- The squared physical L² norm is independent of time. -/
theorem calorimeterMode_norm_sq (c : Constants) (H : Harmonics) (i : ModeIndex)
    {I : Set ℝ} (hI : IsCompact I) (hpos : I ⊆ Ioi 0) (t : ℝ) :
    ‖ampLp (calorimeterMode c H i I t)‖ ^ 2 = ∫ h in I, h / (2 * Real.pi) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal,
    ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
    ampLp_inner (calorimeterMode_valid c H i hI hpos t) (calorimeterMode_valid c H i hI hpos t),
    calorimeterMode_pair c H i hpos]
  calc
    _ = ∫ h in I, ((h / (2 * Real.pi) : ℝ) : ℂ) := by
      apply setIntegral_congr_fun hI.isClosed.measurableSet
      intro h hh
      dsimp only
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
        calorimeterWave_norm_sq I t h hh (show 0 < h from hpos hh).le]
    _ = _ := integral_complex_ofReal

/-- The phase-axis representing modes satisfy the same bound at every time. -/
theorem calorimeterMode_norm_bound (c : Constants) (H : Harmonics) (i : ModeIndex)
    {I : Set ℝ} (hI : IsCompact I) (hpos : I ⊆ Ioi 0) (t : ℝ) :
    ‖ampLp (calorimeterMode c H i I t)‖ ≤ Real.sqrt (∫ h in I, h / (2 * Real.pi)) := by
  rw [← calorimeterMode_norm_sq c H i hI hpos t, Real.sqrt_sq (norm_nonneg _)]

/-- The physical calorimeter mode varies continuously in the one-particle Hilbert space. -/
theorem calorimeterMode_continuous (c : Constants) (H : Harmonics) (i : ModeIndex)
    {I : Set ℝ} (hI : IsCompact I) (hpos : I ⊆ Ioi 0) :
    Continuous fun t => ampLp (calorimeterMode c H i I t) := by
  let u (t : ℝ) := ampLp (calorimeterMode c H i I t)
  let E := ∫ h in I, h / (2 * Real.pi)
  have hvalid (t : ℝ) := calorimeterMode_valid c H i hI hpos t
  have hnorm (t : ℝ) : ‖u t‖ ^ 2 = E := calorimeterMode_norm_sq c H i hI hpos t
  have hm := hI.isClosed.measurableSet
  apply continuous_iff_continuousAt.mpr
  intro t
  have hpair : Continuous fun s => ⟪u t, u s⟫_ℂ := by
    simp only [u, ampLp_inner (hvalid t) (hvalid _), calorimeterMode_pair c H i hpos]
    apply continuous_of_dominated (bound := fun h => h / (2 * Real.pi))
    · intro s
      exact ((Complex.continuous_conj.measurable.comp (calorimeterWave_measurable hI t)).mul
        (calorimeterWave_measurable hI s)).aestronglyMeasurable
    · intro s
      filter_upwards [ae_restrict_mem hm] with h hh
      rw [norm_mul, Complex.norm_conj, calorimeterWave_norm I t h hh,
        calorimeterWave_norm I s h hh, ← pow_two, div_pow,
        Real.sq_sqrt (show 0 < h from hpos hh).le, Real.sq_sqrt (by positivity)]
    · exact (continuous_id.div_const (2 * Real.pi)).continuousOn.integrableOn_compact hI
    · filter_upwards [ae_restrict_mem hm] with h hh
      simp only [calorimeterWave, indicator_of_mem hh]
      unfold cis
      fun_prop
  have hd (s : ℝ) : dist (u s) (u t) = Real.sqrt (E - 2 * (⟪u t, u s⟫_ℂ).re + E) := by
    rw [dist_comm, dist_eq_norm]
    rw [← Real.sqrt_sq (norm_nonneg (u t - u s)), @norm_sub_sq ℂ, hnorm, hnorm]
    rfl
  change Tendsto u (𝓝 t) (𝓝 (u t))
  rw [tendsto_iff_dist_tendsto_zero]
  have hc : Continuous fun s => Real.sqrt (E - 2 * (⟪u t, u s⟫_ℂ).re + E) :=
    Real.continuous_sqrt.comp ((continuous_const.sub (continuous_const.mul
      (Complex.continuous_re.comp hpair))).add continuous_const)
  simp_rw [hd]
  simpa only [← hd t, dist_self] using (hc.continuousAt (x := t)).tendsto

end QG.Scalar.Evaporation
