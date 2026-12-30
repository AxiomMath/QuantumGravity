import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow
import QG.Scalar.Measurements.Stations.Waves.StationWaveComplex
import QG.Scalar.Measurements.Stations.Cells.StationCellSlice

/-! Continuous radial L² slices of the localized real and imaginary advanced fields. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem advancedField_continuousAt {a b : ℝ} {V Y f : ℝ × ℝ → ℝ}
    (hY : StationWaveAdvancedField a b V Y f) {p : ℝ × ℝ}
    (ha : a ≤ p.1) (hb : p.1+p.2 ≤ b) (hr : 0 ≤ p.2) : ContinuousAt Y p := by
  rcases hr.eq_or_lt with h | h
  · have ht : p.1 ≤ b := by linarith only [hb, h]
    rw [show p = (p.1, 0) from Prod.ext rfl h.symm]
    exact (hY.axis p.1 ⟨ha, ht⟩).1.continuousAt
  · exact (hY.equation p ha hb h).1.continuousAt

private theorem advancedLoad_regular {a l b : ℝ} (hl : l < b) {V Y f χ : ℝ × ℝ → ℝ}
    (hY : StationWaveAdvancedField a b V Y f) (hc : Continuous χ) (hk : HasCompactSupport χ)
    (hS : ∀ p ∈ tsupport χ, a < p.1 ∧ p.1 < l ∧ p.1+p.2 < b) :
    Continuous (stationWaveLoad χ Y) ∧ HasCompactSupport (stationWaveLoad χ Y) := by
  refine ⟨continuous_iff_continuousAt.mpr fun p => ?_, hk.mono fun p hp hpχ => ?_⟩
  · by_cases hp : p ∈ tsupport χ
    · obtain ⟨hta, htl, hCone⟩ := hS p hp
      have htb := htl.trans hl
      let r (q : ℝ × ℝ) := (q.1, max q.2 0)
      have hr : Continuous r := continuous_fst.prodMk (continuous_snd.max continuous_const)
      have hBound : (r p).1 + (r p).2 ≤ b := by
        change p.1 + max p.2 0 ≤ b
        rcases le_total 0 p.2 with hp₂ | hp₂
        · rw [max_eq_left hp₂]
          exact hCone.le
        · simpa only [max_eq_right hp₂, add_zero] using htb.le
      have hAt := advancedField_continuousAt hY (p := r p) hta.le hBound (le_max_right p.2 0)
      have hNear : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 ∈ Ioo a b :=
        (continuous_fst.tendsto p).eventually (isOpen_Ioo.mem_nhds ⟨hta, htb⟩)
      have hGerm : stationWaveLoad χ Y =ᶠ[𝓝 p] fun q => χ q * Y (r q) := by
        filter_upwards [hNear] with q hq
        by_cases hx : 0 < q.2
        · simp [stationWaveLoad, r, hx, max_eq_left hx.le]
        · simp [stationWaveLoad, r, hx, max_eq_right (le_of_not_gt hx),
            (hY.axis q.1 ⟨hq.1.le, hq.2.le⟩).2]
      exact (hc.continuousAt.mul (hAt.comp hr.continuousAt)).congr_of_eventuallyEq hGerm
    · have hGerm : stationWaveLoad χ Y =ᶠ[𝓝 p] (fun _ => 0) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with q hq
        change χ q = 0 at hq
        simp [stationWaveLoad, hq]
      exact continuousAt_const.congr_of_eventuallyEq hGerm
  · exact hp (by simp [stationWaveLoad, show χ p = 0 from hpχ])

private theorem advancedField_sq_integrable {a b s : ℝ} {V Y f : ℝ × ℝ → ℝ}
    (hY : StationWaveAdvancedField a b V Y f) (ha : a ≤ s) (hb : s ≤ b) :
    IntegrableOn (fun r : ℝ => (Y (s,r))^2) (Ioc 0 (b-s)) volume := by
  have hCont : ContinuousOn (fun r : ℝ => Y (s,r)) (Icc 0 (b-s)) := by
    intro r hr
    have hCone : s + r ≤ b := by linarith only [hr.2]
    exact ((advancedField_continuousAt hY ha hCone hr.1).comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  exact ((hCont.pow 2).intervalIntegrable_of_Icc (sub_nonneg.mpr hb)).1

/-- The localized advanced fields give a continuous complex radial L² path and
its squared norm is bounded by the two physical slice integrals. -/
theorem stationWaveAdvancedPath {a l b : ℝ} (ha : a < l) (hl : l < b)
    {V Y Z f g : ℝ × ℝ → ℝ} (hY : StationWaveAdvancedField a b V Y f)
    (hZ : StationWaveAdvancedField a b V Z g) {χ : ℝ × ℝ → ℝ}
    (hc : Continuous χ) (hk : HasCompactSupport χ) (hχ : ∀ p, |χ p| ≤ 1)
    (hS : ∀ p ∈ tsupport χ, a < p.1 ∧ p.1 < l ∧ p.1+p.2 < b) :
    ∃ U : ℝ → Lp ℂ 2 (volume : Measure ℝ), Continuous U ∧
      (∀ s, ⇑(U s) =ᵐ[volume] fun x : ℝ => if 0 < x then
        χ (s,x) • ((Y (s,x):ℂ) + Complex.I * (Z (s,x):ℂ)) else 0) ∧
      ∀ s ∈ Icc a l, ‖U s‖^2 ≤ (∫ x in (0:ℝ)..(b-s), (Y (s,x))^2) +
        ∫ x in (0:ℝ)..(b-s), (Z (s,x))^2 := by
  obtain ⟨hCY, hKY⟩ := advancedLoad_regular hl hY hc hk hS
  obtain ⟨hCZ, hKZ⟩ := advancedLoad_regular hl hZ hc hk hS
  obtain ⟨u, hu, _, huRep, _⟩ := stationCellSlice hCY hKY
  obtain ⟨v, hv, _, hvRep, _⟩ := stationCellSlice hCZ hKZ
  let U (s : ℝ) := stationWaveComplex (u s) + Complex.I • stationWaveComplex (v s)
  have hU : Continuous U := (stationWaveComplex.continuous.comp hu).add
    ((stationWaveComplex.continuous.comp hv).const_smul Complex.I)
  have hRep (s : ℝ) : ⇑(U s) =ᵐ[volume] fun r : ℝ => if 0 < r then
      χ (s,r) • ((Y (s,r):ℂ) + Complex.I * (Z (s,r):ℂ)) else 0 := by
    filter_upwards [Lp.coeFn_add (stationWaveComplex (u s)) (Complex.I • stationWaveComplex (v s)),
      Lp.coeFn_smul Complex.I (stationWaveComplex (v s)), stationWaveComplex_apply (u s),
      stationWaveComplex_apply (v s), huRep s, hvRep s] with r hadd hsmul hReal hImag hry hrz
    simp only [U, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hReal, hImag, hry, hrz]
    by_cases hr : 0 < r
    · simp only [stationWaveLoad, hr, ite_true, Complex.ofReal_mul, Complex.real_smul, smul_eq_mul]
      ring
    · simp [stationWaveLoad, hr]
  refine ⟨U, hU, hRep, ?_⟩
  intro s hs
  have hTime : uIcc a l ⊆ Icc a b :=
    uIcc_subset_Icc ⟨le_rfl, (ha.trans hl).le⟩ ⟨ha.le, hl.le⟩
  obtain ⟨hsA, hsB⟩ := hTime (Icc_subset_uIcc hs)
  have hR : 0 ≤ b-s := sub_nonneg.mpr hsB
  have hOutside : ∀ᵐ r ∂volume, r ∉ Ioc 0 (b-s) → (U s) r = 0 := by
    filter_upwards [hRep s] with r hr hout
    by_cases hp : 0 < r
    · have hz : χ (s,r) = 0 := image_eq_zero_of_notMem_tsupport fun ht =>
        hout ⟨hp, by linarith only [(hS (s,r) ht).2.2]⟩
      simp [hr, hp, hz]
    · simp [hr, hp]
  have hNorm : ‖U s‖^2 = ∫ r in Ioc 0 (b-s), ‖(U s) r‖^2 := calc
    _ = ∫ r, ‖(U s) r‖^2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      simp only [inner_self_eq_norm_sq]
    _ = ∫ r, (Ioc 0 (b-s)).indicator (fun r => ‖(U s) r‖^2) r := by
      apply integral_congr_ae
      filter_upwards [hOutside] with r hr
      by_cases h : r ∈ Ioc 0 (b-s)
      · rw [indicator_of_mem h]
      · simp [indicator_of_notMem h, hr h]
    _ = _ := integral_indicator measurableSet_Ioc
  have hYInt := advancedField_sq_integrable hY hsA hsB
  have hZInt := advancedField_sq_integrable hZ hsA hsB
  rw [hNorm, intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR,
    ← integral_add hYInt hZInt]
  refine integral_mono_ae ((Lp.memLp (U s)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).integrableOn
    (hYInt.add hZInt) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (hRep s)] with r hr hUr
  have hPair (y z : ℝ) : ‖(y:ℂ) + Complex.I * (z:ℂ)‖^2 = y^2 + z^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im, pow_two]
  change ‖(U s) r‖^2 ≤ (Y (s,r))^2 + (Z (s,r))^2
  rw [hUr, ite_eq_left hr.1, norm_smul, mul_pow, Real.norm_eq_abs, hPair]
  have hχSq : |χ (s,r)|^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hχ (s,r)) 2
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hχSq
    (add_nonneg (sq_nonneg (Y (s,r))) (sq_nonneg (Z (s,r))))

end QG.Scalar.Measurements.Stations
