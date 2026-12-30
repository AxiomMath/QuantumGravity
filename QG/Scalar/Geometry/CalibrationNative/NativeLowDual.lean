import QG.Scalar.Geometry.Radial.Mesh.RadialFittedAmplitude
import QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

/-! Ordinary scalar amplitude detection below a strict frequency cutoff. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate ContDiff

namespace QG.Scalar.Geometry

open ScalarModel Boson QG.Canonical.BH.FractionSymbol
open private normAmp_scalar_part_le from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1300000

private theorem weighted_amp_of_unit {f : Amp} (hf : Amplitude f) {χ : Space3 → ℝ}
    (hχ : Continuous χ) (hr : ∀ k, χ k ∈ Icc 0 1) : Amplitude (weightedAmp f χ) := by
  refine ⟨fun i => ?_, hf.2.mono fun k hk => screen_smul (χ k : ℂ) hk⟩
  change MemLp (fun k => (χ k : ℂ) * f k i) 2 volume
  refine (hf.1 i).mono ((Complex.continuous_ofReal.comp hχ).aestronglyMeasurable.mul
    (hf.1 i).aestronglyMeasurable) (.of_forall fun k => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr k).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hr k).2

private theorem weighted_amp_norm_le {f : Amp} (hf : Amplitude f) {χ : Space3 → ℝ}
    (hχ : Continuous χ) (hr : ∀ k, χ k ∈ Icc 0 1) : normAmp (weightedAmp f χ) ≤ normAmp f := by
  have hg := weighted_amp_of_unit hf hχ hr
  unfold normAmp pairAmp
  rw [← RCLike.re_eq_complex_re, ← integral_re (amplitude_integrable hg hg),
    ← integral_re (amplitude_integrable hf hf)]
  apply Real.sqrt_le_sqrt
  refine integral_mono (amplitude_integrable hg hg).re (amplitude_integrable hf hf).re fun k => ?_
  simp only [RCLike.re_eq_complex_re, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  change ‖(χ k : ℂ) * f k i‖ ^ 2 ≤ ‖f k i‖ ^ 2
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr k).1]
  exact pow_le_pow_left₀ (mul_nonneg (hr k).1 (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) (hr k).2) 2

private theorem weighted_amp_pair_scalar (χ : Space3 → ℝ) (f g : Amp) :
    pairAmp (weightedAmp (scalar f) χ) g = pairAmp f (weightedAmp (scalar g) χ) := by
  apply integral_congr_ae
  refine .of_forall fun k => Finset.sum_congr rfl fun i _ => ?_
  rcases i with a | a
  · simp [weightedAmp, scalar]
  · cases a
    change conj ((χ k : ℂ) * f k sc) * g k sc = conj (f k sc) * ((χ k : ℂ) * g k sc)
    rw [map_mul, Complex.conj_ofReal]
    ring

private theorem weighted_scalar_annular {f : Amp} (hf : Annular f) {χ : Space3 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hr : ∀ k, χ k ∈ Icc 0 1) : Annular (weightedAmp (scalar f) χ) := by
  refine ⟨weighted_amp_of_unit (amplitude_scalar_part hf.1) hχ.continuous hr, ?_, ?_⟩
  · rintro (a | a) m
    · simpa [weightedAmp, scalar] using (contDiff_const (c := (0 : ℂ)) : ContDiff ℝ m fun _ : Space3 => (0 : ℂ))
    · cases a
      exact ((hχ.of_le (WithTop.coe_le_coe.mpr le_top)).smul (hf.2.1 sc m))
  · obtain ⟨a,b,ha,hab,hOff⟩ := hf.2.2
    refine ⟨a,b,ha,hab,fun k hk => ?_⟩
    funext i
    rcases i with c | c <;> simp [weightedAmp, hOff k hk, scalar, sc]

/-- Uniform imaginary readings against scalar annular probes lying
entirely below the cutoff control the exact projected Fourier L² norm.
No regularity at zero frequency is required of the amplitude. -/
theorem scalar_low_lpNorm_le_of_annular_im_bound {f : Amp} (hf : Amplitude f)
    {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (h : ∀ v, Annular v → ScalarOnly v → (∀ k : Space3, ρ ≤ ‖k‖ → v k = 0) →
      |(pairAmp f v).im| ≤ M * normAmp v) :
    lpNorm ({k : Space3 | ‖k‖ < ρ}.indicator (fun k => f k sc)) 2 volume ≤ M := by
  let U := {k : Space3 | 0 < ‖k‖ ∧ ‖k‖ < ρ}
  let r (n : ℕ) := ρ / (n + 3 : ℝ)
  let K (n : ℕ) := {k : Space3 | r n ≤ ‖k‖ ∧ ‖k‖ ≤ ρ - r n}
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hK (n : ℕ) : IsClosed (K n) := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hKU (n : ℕ) : K n ⊆ U := fun k hk => ⟨(hr n).trans_le hk.1, by linarith [hk.2, hr n]⟩
  have hExist (n : ℕ) := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hU (hK n) (hKU n)
  choose χ hχ hχRange hχSupport hχOne using hExist
  have hχUnit (n : ℕ) (k : Space3) : χ n k ∈ Icc 0 1 := hχRange n ⟨k,rfl⟩
  have hχBound (n : ℕ) :
      normAmp (weightedAmp (scalar f) (χ n)) ≤ M := by
    apply normAmp_le_of_annular_im_bound
      (weighted_amp_of_unit (amplitude_scalar_part hf) (hχ n).continuous (hχUnit n)) hM
    intro v hv
    let w := weightedAmp (scalar v) (χ n)
    have hw : Annular w := weighted_scalar_annular hv (hχ n) (hχUnit n)
    have hScalar : ScalarOnly w := .of_forall fun k i j => by simp [w, weightedAmp, tt, scalar]
    have hLow (k : Space3) (hk : ρ ≤ ‖k‖) : w k = 0 := by
      have hOff : χ n k = 0 := by
        by_contra hn
        have hm : k ∈ Function.support (χ n) := hn
        rw [hχSupport n] at hm
        exact (not_lt_of_ge hk) hm.2
      simp [w, weightedAmp, hOff]
    rw [weighted_amp_pair_scalar]
    exact (h w hw hScalar hLow).trans (mul_le_mul_of_nonneg_left
      ((weighted_amp_norm_le (amplitude_scalar_part hv.1) (hχ n).continuous (hχUnit n)).trans
        (normAmp_scalar_part_le hv.1)) hM)
  let g (n : ℕ) (k : Space3) := χ n k • f k sc
  let G := ({k : Space3 | ‖k‖ < ρ} : Set Space3).indicator (fun k => f k sc)
  have hG : MemLp G 2 volume := (hf.1 sc).indicator
    (measurableSet_lt measurable_norm measurable_const).nullMeasurableSet
  have hg (n : ℕ) : MemLp (g n) 2 volume :=
    (weighted_amp_of_unit (amplitude_scalar_part hf) (hχ n).continuous (hχUnit n)).1 sc
  have hLp (n : ℕ) : lpNorm (g n) 2 volume ≤ M := by
    let z := weightedAmp (scalar f) (χ n)
    have hz := weighted_amp_of_unit (amplitude_scalar_part hf) (hχ n).continuous (hχUnit n)
    have hScalar : scalar z = z := by
      funext k i
      rcases i with a | a <;> simp [z, weightedAmp, scalar, sc]
    change lpNorm (fun k => z k sc) 2 volume ≤ M
    rw [← normAmp_scalar_eq_lpNorm hz, hScalar]
    exact hχBound n
  have hrLim : Tendsto r atTop (𝓝 0) := by
    have hDen : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [r, div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hDen).const_mul ρ
  have hEq : ∀ᵐ k ∂volume, ∀ᶠ n in atTop, g n k = G k := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    by_cases hkn : ‖k‖ < ρ
    · have hkn₀ : 0 < ‖k‖ := norm_pos_iff.mpr hk
      have hne : ∀ᶠ n in atTop, r n < min ‖k‖ (ρ - ‖k‖) :=
        hrLim.eventually (Iio_mem_nhds (lt_min hkn₀ (sub_pos.mpr hkn)))
      filter_upwards [hne] with n hn
      have hkK : k ∈ K n := ⟨(hn.trans_le (min_le_left _ _)).le,
        by linarith [hn.trans_le (min_le_right ‖k‖ (ρ - ‖k‖))]⟩
      rw [show g n k = χ n k • f k sc from rfl, (hχOne n k).mp hkK, one_smul,
        show G k = f k sc from indicator_of_mem (show k ∈ {p : Space3 | ‖p‖ < ρ} from hkn) _]
    · refine .of_forall fun n => ?_
      have hOff : χ n k = 0 := by
        by_contra hn
        have hm : k ∈ Function.support (χ n) := hn
        rw [hχSupport n] at hm
        exact hkn hm.2
      rw [show g n k = χ n k • f k sc from rfl, hOff, zero_smul,
        show G k = 0 from indicator_of_notMem (show k ∉ {p : Space3 | ‖p‖ < ρ} from hkn) _]
  have hLim : Tendsto (fun n => ∫ k, ‖g n k‖ ^ (2 : ℕ)) atTop (𝓝 (∫ k, ‖G k‖ ^ (2 : ℕ))) := by
    refine tendsto_integral_of_dominated_convergence (fun k => ‖f k sc‖ ^ (2 : ℕ))
      (fun n => (hg n).aestronglyMeasurable.norm.pow _) ((hf.1 sc).integrable_norm_pow (by decide)) ?_ ?_
    · intro n
      filter_upwards with k
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [show g n k = χ n k • f k sc from rfl, norm_smul, Real.norm_of_nonneg (hχUnit n k).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχUnit n k).2
    · exact hEq.mono fun k hk => tendsto_const_nhds.congr' (hk.mono fun n hn => congrArg (fun a : ℂ => ‖a‖ ^ (2 : ℕ)) hn.symm)
  have hs (F : Space3 → ℂ) (hF : MemLp F 2 volume) :
      lpNorm F 2 volume = Real.sqrt (∫ k, ‖F k‖ ^ (2 : ℕ)) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hF.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div]
  exact le_of_tendsto ((Real.continuous_sqrt.continuousAt.tendsto.comp hLim).congr'
    (.of_forall fun n => (hs (g n) (hg n)).symm)) (.of_forall hLp) |> fun hlim => (hs G hG).trans_le hlim

end QG.Scalar.Geometry
