import QG.Scalar.Measurements.Stations.Waves.StationWaveModeSum
import QG.Scalar.Measurements.NullFaces.Flux.FaceHalfDensity

/-! Closure of a smooth single-mode reading in the canonical Dirichlet energy. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Laboratory
open scoped Classical ContDiff ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

attribute [local instance] faceMasterSpeciesCountable faceMasterModeCountable
  faceMasterModeMeasurable faceMasterModeSingleton

open private modeEnergy derivative_lt_top smoothList_finite
  from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore
open private faceAffineInner faceAffineIntegral facePosition_tendsto
  from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma

private def single (m : ModeIndex) (f : ℝ → ℝ) : Profile :=
  fun j => if j = m then f else 0

private theorem single_energy {B : ℝ} (m : ModeIndex) (f : ℝ → ℝ) :
    energyForm true B (single m f) = modeEnergy true B (single m f) m := by
  change (∑' j, modeEnergy true B (single m f) j) = _
  apply tsum_eq_single m
  intro j hj
  simp [modeEnergy, single, hj]

private theorem single_approx {B : ℝ} (hb : 0 < B) (m : ModeIndex)
    {f : ℝ → ℝ} (hf : energyDomain true B (single m f)) :
    ∃ (g : ℕ → ℝ → ℝ) (hd : ∀ n, energyDomain true B (single m (g n))),
      (∀ n, ContDiff ℝ ∞ (g n) ∧ tsupport (g n) ⊆ Ioo 0 B) ∧
      Tendsto (fun n => faceEnergy (hd n)) atTop (𝓝 (faceEnergy hf)) := by
  have hmf : Measurable f := by simpa [single] using (hf.1.1 m).1
  have hzero (t : ℝ) (ht : t ∉ Ioo 0 B) : f t = 0 := by
    simpa [single] using (hf.1.1 m).2 t ht
  have hac : AbsolutelyContinuousOnInterval f 0 B := by
    simpa [single] using hf.2.1 m
  have hfin : (∫⁻ t in Ioo 0 B, ENNReal.ofReal (deriv f t ^ 2)) < ⊤ := by
    simpa [single] using derivative_lt_top hf.2.2 m
  have happrox (n : ℕ) := faceRadial_core hb hmf hac (hzero 0 (by simp)) (hzero B (by simp))
    hfin (order true m) (ε := (1 / ((n : ℝ) + 1)) ^ 2) (by positivity)
  choose g hgs hgt he using happrox
  have hd (n : ℕ) : energyDomain true B (single m (g n)) := by
    apply faceEnergyDomain_smooth hb
    apply smoothList_finite {m}
    · intro j hj
      simp [single, show j ≠ m by simpa using hj]
    · intro j
      by_cases hj : j = m
      · simpa [single, hj] using hgs n
      · rw [show single m (g n) j = 0 from ite_eq_right hj]
        exact contDiff_const
    · intro j
      by_cases hj : j = m <;> simp [single, hj, hgt n]
  refine ⟨g, hd, fun n => ⟨hgs n, hgt n⟩, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  apply le_of_sq_le_sq _ (by positivity)
  have hsub : single m f - single m (g n) = single m (f - g n) := by
    funext j
    by_cases hj : j = m <;> simp [single, hj]
  rw [dist_comm, faceEnergy_dist_sq hb, hsub, single_energy]
  simpa only [modeEnergy, single, ite_true, ENNReal.toReal_ofReal (sq_nonneg _)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (he n).le

private theorem single_test_memLp {B : ℝ} (m : ModeIndex) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 B)) :
    MemLp (faceMasterProfile (single m ((Ioo 0 B).indicator g))) 2 (faceAffineMeasure B) := by
  let T := single m ((Ioo 0 B).indicator g)
  have hm : Measurable ((Ioo 0 B).indicator g) := by
    rw [← piecewise_eq_indicator]
    exact (hg.mono Ioo_subset_Icc_self).measurable_piecewise continuousOn_const measurableSet_Ioo
  have hT : Measurable (faceMasterProfile T) :=
    measurable_from_prod_countable_right fun j => by
      by_cases hj : j = m
      · simpa [faceMasterProfile, T, single, hj] using hm
      · simp [faceMasterProfile, T, single, hj]
  apply faceSquare_memLp hT
  rw [faceAffineMeasure, lintegral_prod _ (hT.pow_const 2).ennreal_ofReal.aemeasurable,
    lintegral_count, tsum_eq_single m]
  · have hi : IntegrableOn (fun t => g t ^ 2) (Ioo 0 B) :=
      (hg.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hEq : (fun t => ENNReal.ofReal (faceMasterProfile T (m,t) ^ 2)) =ᵐ[
        volume.restrict (Ioo 0 B)] (fun t => ENNReal.ofReal (g t ^ 2)) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht => by
        simp [faceMasterProfile, T, single, indicator_of_mem ht]
    rw [lintegral_congr_ae hEq, ← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  · intro j hj
    simp [faceMasterProfile, T, single, hj]

private theorem single_integral_eq_inner {B : ℝ} (hb : 0 < B) (m : ModeIndex)
    {F : Profile} {g : ℝ → ℝ} (hF : MemLp (faceMasterProfile F) 2 (faceAffineMeasure B))
    (hg : ContinuousOn g (Icc 0 B)) :
    IntervalIntegrable (fun t => F m t * g t) volume 0 B ∧
      (∫ t in (0:ℝ)..B, F m t * g t) =
        ⟪hF.toLp _, (single_test_memLp m hg).toLp _⟫_ℝ := by
  let T := single m ((Ioo 0 B).indicator g)
  have hT : MemLp (faceMasterProfile T) 2 (faceAffineMeasure B) := single_test_memLp m hg
  have hAE := faceAffineInner hF hT
  have hi := (L2.integrable_inner (𝕜 := ℝ) (hF.toLp _) (hT.toLp _)).congr hAE
  have hcut : (fun t => F m t * T m t) =ᵐ[volume.restrict (Ioo 0 B)]
      (fun t => F m t * g t) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => by
      simp [T, single, indicator_of_mem ht]
  constructor
  · have hm := Measure.ae_count_iff.mp (hi.prod_right_ae (μ := Measure.count)) m
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le]
    exact hm.congr hcut
  · change _ = ⟪hF.toLp _,hT.toLp _⟫_ℝ
    rw [L2.inner_def, integral_congr_ae hAE, faceAffineIntegral hi, tsum_eq_single m]
    · rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae hcut.symm
    · intro j hj
      simp [T, single, hj]

private theorem single_read_tendsto {B : ℝ} (hb : 0 < B) (m : ModeIndex)
    {G : ℝ → ℝ} {F : Profile} {T : ℕ → Profile}
    (hG : ∀ t ∈ Icc 0 B, ContDiffAt ℝ 1 G t)
    (hf : energyDomain true B F) (hd : ∀ n, energyDomain true B (T n))
    (ht : Tendsto (fun n => faceEnergy (hd n)) atTop (𝓝 (faceEnergy hf))) :
    Tendsto (fun n => ∫ t in (0:ℝ)..B, T n m t * deriv G t - deriv (T n m) t * G t)
      atTop (𝓝 (∫ t in (0:ℝ)..B, F m t * deriv G t - deriv (F m) t * G t)) := by
  have hGc : ContinuousOn G (Icc 0 B) :=
    fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hDG : ContinuousOn (deriv G) (Icc 0 B) := fun t ht =>
    ((hG t ht).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  let p := (single_test_memLp m hDG).toLp _
  let q := (single_test_memLp m hGc).toLp _
  have hI {A : Profile} (ha : energyDomain true B A) :
      (∫ t in (0:ℝ)..B, A m t * deriv G t - deriv (A m) t * G t) =
        ⟪facePosition hb ha,p⟫_ℝ - ⟪(faceEnergy ha).fst,q⟫_ℝ := by
    have hP := facePosition_memLp hb ha
    have hD := faceDerivative_memLp ha
    obtain ⟨hiP, h₁⟩ := single_integral_eq_inner hb m hP hDG
    obtain ⟨hiD, h₂⟩ := single_integral_eq_inner hb m hD hGc
    change IntervalIntegrable (fun t => deriv (A m) t * G t) volume 0 B at hiD
    rw [intervalIntegral.integral_sub hiP hiD]
    exact congrArg₂ (· - ·) h₁ h₂
  simp_rw [hI (hd _), hI hf]
  have hD : Continuous (@WithLp.fst 2 (FaceAffineL2 B) (FaceAffineL2 B)) :=
    WithLp.continuous_fst _ _ _
  exact ((facePosition_tendsto hb hf hd ht).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := p))).sub
      ((hD.continuousAt.tendsto.comp ht).inner (𝕜 := ℝ) (tendsto_const_nhds (x := q)))

/-- Energy convergence passes a reading in one selected mode to the limiting profile. -/
theorem stationWaveReadLimit {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b C : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z}
    {H : Harmonics} (V : Canonical.Null.Inverse H D true C) (w : Label) (m : ModeIndex)
    {G : ℝ → ℝ} (hG : ∀ s ∈ Icc 0 D.B, ContDiffAt ℝ 1 G s)
    {F : Profile} {T : ℕ → Profile}
    (hf : energyDomain true D.B F) (hd : ∀ n, energyDomain true D.B (T n))
    (ht : Tendsto (fun n => faceEnergy (hd n)) atTop (𝓝 (faceEnergy hf)))
    (h : ∀ n, (∫ s in (0:ℝ)..D.B, T n m s * deriv G s - deriv (T n m) s * G s) =
      2 * (pairAmp (amplitude c.hbar w) (V.f (T n))).im) :
    (∫ s in (0:ℝ)..D.B, F m s * deriv G s - deriv (F m) s * G s) =
      2 * (pairAmp (amplitude c.hbar w) (V.f F)).im := by
  have hb := D.regular.2.2.2.2.2.2.1
  have hHalf := faceHalf_of_energy_tendsto hb hf hd ht
  have hFAmp := (V.norm F hf.1).1
  have hTAmp (n : ℕ) := (V.norm (T n) (hd n).1).1
  have hAmp : Tendsto (fun n => ampLp (V.f (T n))) atTop (𝓝 (ampLp (V.f F))) := by
    rw [tendsto_iff_dist_tendsto_zero] at hHalf ⊢
    apply squeeze_zero (fun _ => dist_nonneg) _
      (by simpa only [mul_zero] using hHalf.const_mul C)
    intro n
    have hSub := completed_sub_profiles hf.1 (hd n).1
    have hSubAmp := V.norm _ hSub
    have hLinear : V.f (F - T n) =ᵐ[volume] V.f F - V.f (T n) := by
      simpa only [neg_one_smul, sub_eq_add_neg, add_comm] using
        V.realLinear (T n) F (hd n).1 hf.1 (-1)
    rw [dist_comm (faceHalf (hd n).1) (faceHalf hf.1), faceHalf_dist,
      dist_comm, dist_eq_norm, ← ampLp_sub hFAmp (hTAmp n),
      ← ampLp_congr hSubAmp.1 (amplitude_sub hFAmp (hTAmp n)) hLinear, ampLp_norm hSubAmp.1]
    exact hSubAmp.2.2
  have hw := amplitude_valid c.quantum w
  have hPair := (tendsto_const_nhds (x := ampLp (amplitude c.hbar w))).inner (𝕜 := ℂ) hAmp
  have hLimit : Tendsto (fun n => 2 * (pairAmp (amplitude c.hbar w) (V.f (T n))).im)
      atTop (𝓝 (2 * (pairAmp (amplitude c.hbar w) (V.f F)).im)) := by
    simp_rw [← ampLp_inner hw hFAmp, ← ampLp_inner hw (hTAmp _)]
    exact ((Complex.continuous_im.tendsto _).comp hPair).const_mul 2
  exact tendsto_nhds_unique (single_read_tendsto hb m hG hf hd ht)
    (hLimit.congr fun n => (h n).symm)

/-- The single-mode reading of the affine Dirichlet trace is determined by its smooth tests. -/
theorem stationWaveReadClosure {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b C : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z}
    {H : Harmonics} (V : Canonical.Null.Inverse H D true C) (w : Label) (m : ModeIndex)
    {G : ℝ → ℝ} (hG : ∀ s ∈ Icc 0 D.B, ContDiffAt ℝ 1 G s)
    (h : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ Ioo 0 D.B →
      (∫ s in (0:ℝ)..D.B, f s * deriv G s - deriv f s * G s) =
        2 * (pairAmp (amplitude c.hbar w) (V.f (fun j => if j = m then f else 0))).im)
    (f : ℝ → ℝ) (hf : energyDomain true D.B (fun j => if j = m then f else 0)) :
    (∫ s in (0:ℝ)..D.B, f s * deriv G s - deriv f s * G s) =
      2 * (pairAmp (amplitude c.hbar w) (V.f (fun j => if j = m then f else 0))).im := by
  have hb := D.regular.2.2.2.2.2.2.1
  let F := single m f
  obtain ⟨g, hd, hg, ht⟩ := single_approx hb m (show energyDomain true D.B F from hf)
  have hEval (a : ℝ → ℝ) : single m a m = a := ite_eq_left rfl
  have hStep (n : ℕ) :
      (∫ s in (0:ℝ)..D.B, single m (g n) m s * deriv G s - deriv (single m (g n) m) s * G s) =
        2 * (pairAmp (amplitude c.hbar w) (V.f (single m (g n)))).im := by
    rw [hEval]
    exact h (g n) (hg n).1 (hg n).2
  change _ = 2 * (pairAmp (amplitude c.hbar w) (V.f (single m f))).im
  simpa only [F, hEval] using stationWaveReadLimit V w m hG (F := F) hf hd ht hStep

end QG.Scalar.Measurements.Stations
