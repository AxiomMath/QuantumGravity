import QG.Canonical.BlackHoles.ReleasedColumn
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! The centered line window in the physical hard-pressure Fourier reading. -/

noncomputable section

open Filter Function MeasureTheory
open scoped FourierTransform ContDiff SchwartzMap
open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.ReleasedColumn

namespace QG.Scalar.Binding.PressureHardWindow

private abbrev prefactor : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

/-- Scalar multiplier of the canonical double Fourier on the hard row. -/
def transform (g : ℝ → ℝ) (q : ℝ) : ℂ :=
  prefactor • ∫ z, (g z : ℂ) * cis (-q * z)

private theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := by
  rw [cis, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  rw [cis, cis, cis, ← Complex.exp_add]
  push_cast
  ring

@[fun_prop] private theorem cis_continuous : Continuous cis := by
  unfold cis
  fun_prop

private def affineReverse (u : ℝ) : ℝ ≃ᵐ ℝ :=
  (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addRight u)

private theorem affineReverse_apply (u v : ℝ) : affineReverse u v = u - v := by
  change -v + u = u - v
  ring

private theorem affineReverse_preserving (u : ℝ) :
    MeasurePreserving (affineReverse u) volume volume := by
  rw [show ⇑(affineReverse u) = fun v => u-v from funext (affineReverse_apply u)]
  exact (volume : Measure ℝ).measurePreserving_sub_left u

/-- The canonical two Fourier transforms factor into the exact window noise
at (d-eta) and the full Hilbert-valued column at (eta).
The Hilbert space can include all unfrozen spectator coordinates. -/
theorem doubleFourier_eq {H : Hilbert} {g : ℝ → ℝ} {f : ℝ → H.E}
    (hg : Continuous g) (hgi : Integrable g) (hf : Continuous f) (hfi : Integrable f)
    (d η : ℝ) :
    doubleFourier g f d η = transform g (d - η) • negativeFourier f η := by
  let F (v u : ℝ) :=
    cis (-η*v) • (((g (u-v) : ℂ) * cis (-d*(u-v))) • f u)
  have hF : AEStronglyMeasurable (uncurry F) ((volume : Measure ℝ).prod volume) := by
    apply Continuous.aestronglyMeasurable
    unfold uncurry F
    fun_prop
  have hn (v u : ℝ) : ‖F v u‖ = ‖g (u-v)‖ * ‖f u‖ := by
    simp [F, norm_smul, cis_norm]
  have hi : Integrable (uncurry F) ((volume : Measure ℝ).prod volume) := by
    apply (integrable_prod_iff' hF).2
    have hsub (u : ℝ) : Integrable (fun v => ‖g (u - v)‖) := by
      have H := ((affineReverse_preserving u).integrable_comp_emb (affineReverse u).measurableEmbedding).2 hgi.norm
      change Integrable (fun v => ‖g (affineReverse u v)‖) at H
      simpa only [affineReverse_apply] using H
    constructor
    · exact ae_of_all _ fun u => ((hsub u).mul_const ‖f u‖).mono'
        (by unfold F; fun_prop) (ae_of_all _ fun v => by
          exact (hn v u).le)
    · have he (u : ℝ) : (∫ v, ‖F v u‖) = (∫ z, ‖g z‖) * ‖f u‖ := by
        simp only [hn, integral_mul_const]
        rw [← (affineReverse_preserving u).integral_comp' (fun z => ‖g z‖)]
        simp only [affineReverse_apply]
      simpa only [uncurry_apply_pair, he] using hfi.norm.const_mul (∫ z, ‖g z‖)
  have hs (u z : ℝ) : F (affineReverse u z) u =
      ((g z : ℂ) * cis (-(d - η) * z)) • (cis (-η * u) • f u) := by
    have hz : u - (u - z) = z := by ring
    dsimp only [F]
    rw [affineReverse_apply, hz, smul_smul, smul_smul]
    congr 1
    calc
      cis (-η * (u - z)) * ((g z : ℂ) * cis (-d * z)) =
          (g z : ℂ) * (cis (-η * (u - z)) * cis (-d * z)) := by ring
      _ = _ := by
        rw [← cis_add, mul_assoc, ← cis_add]
        congr 2
        ring
  have hSep (u : ℝ) : (∫ v, F v u) =
      (∫ z, (g z : ℂ) * cis (-(d - η) * z)) • (cis (-η*u) • f u) := by
    rw [← (affineReverse_preserving u).integral_comp' (fun v => F v u), ← integral_smul_const]
    exact integral_congr_ae (ae_of_all _ (hs u))
  unfold doubleFourier negativeFourier QG.ScalarModel.BH.hardTransform
  calc
    _ = prefactor • prefactor • (∫ v, ∫ u, F v u) := by
      congr 1
      rw [← integral_smul]
      apply integral_congr_ae
      exact ae_of_all _ fun v => by
        change cis (-η*v) • (prefactor • ∫ u, ((g (u-v) : ℂ) * cis (-d*(u-v))) • f u) =
          prefactor • ∫ u, F v u
        rw [smul_comm (cis (-η*v)) prefactor, ← integral_smul]
    _ = prefactor • prefactor • (∫ u, ∫ v, F v u) := by rw [integral_integral_swap hi]
    _ = _ := by
      let z := ∫ z, (g z : ℂ) * cis (-(d - η) * z)
      let w := ∫ u, cis (-η*u) • f u
      simp only [hSep, integral_smul, transform]
      change prefactor • prefactor • z • w = (prefactor • z) • prefactor • w
      rw [smul_assoc, smul_comm z prefactor w]

/-- The restored phase multiplies the same factored column. -/
theorem shiftedWindow_eq {H : Hilbert} {g : ℝ → ℝ} {f : ℝ → H.E}
    (hg : Continuous g) (hgi : Integrable g) (hf : Continuous f) (hfi : Integrable f)
    (b d η : ℝ) :
    shiftedWindow g f b d η = (cis (b*d^2/2) * transform g (d - η)) • negativeFourier f η := by
  rw [shiftedWindow, doubleFourier_eq hg hgi hf hfi, smul_smul]


/-- Normalized dilation by the physical window width. -/
def window (g : ℝ → ℝ) (w z : ℝ) : ℝ := (Real.sqrt w)⁻¹ * g (z / w)

/-- The physical sign and the half-density power in the normalized dilation. -/
theorem transform_window (g : ℝ → ℝ) {w : ℝ} (hw : 0 < w) (q : ℝ) :
    transform (window g w) q = Real.sqrt w • transform g (w * q) := by
  let F (y : ℝ) := (g y : ℂ) * cis (-(w * q) * y)
  have he (x : ℝ) : ((window g w x : ℝ) : ℂ) * cis (-q * x) =
      (Real.sqrt w)⁻¹ • F (w⁻¹ * x) := by
    have hx : -(w * q) * (w⁻¹ * x) = -q * x := by field_simp
    change (((Real.sqrt w)⁻¹ * g (x / w) : ℝ) : ℂ) * cis (-q * x) =
      (Real.sqrt w)⁻¹ • ((g (w⁻¹ * x) : ℂ) * cis (-(w * q) * (w⁻¹ * x)))
    rw [hx]
    simp only [div_eq_inv_mul, Complex.ofReal_mul, Complex.real_smul, mul_assoc]
  have h : (∫ x, ((window g w x : ℝ) : ℂ) * cis (-q * x)) =
      (Real.sqrt w)⁻¹ • (w • ∫ y, F y) := by
    simp_rw [he, integral_smul, Measure.integral_comp_inv_mul_left, abs_of_pos hw]
  unfold transform
  have hA : (Real.sqrt w)⁻¹ * w = Real.sqrt w := by
    calc
      _ = (Real.sqrt w)⁻¹ * (Real.sqrt w)^2 := congrArg _ (Real.sq_sqrt hw.le).symm
      _ = _ := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hw).ne', one_mul]
  rw [h, smul_smul ((Real.sqrt w)⁻¹) w, hA]
  exact smul_comm prefactor (Real.sqrt w) _

/-- Fourier convention bridge for Schwartz seminorms in the physical
frequency rather than Mathlib's unit-cycle frequency. -/
theorem transform_eq_fourier (g : ℝ → ℝ) (q : ℝ) :
    transform g q = prefactor • 𝓕 (fun z : ℝ => (g z : ℂ)) (q / (2 * Real.pi)) := by
  rw [transform, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have hz : -2 * Real.pi * z * (q / (2 * Real.pi)) = -q * z := by
    field_simp
  change (g z : ℂ) * cis (-q*z) =
    Complex.exp (↑(-2 * Real.pi * z * (q / (2 * Real.pi))) * Complex.I) • (g z : ℂ)
  rw [hz, cis, mul_comm Complex.I, smul_eq_mul, mul_comm]

/-- The normalized hard-window derivative in its exact physical scale. -/
theorem iteratedDeriv_transform_window (g : ℝ → ℝ) {w : ℝ} (hw : 0 < w)
    (h : ContDiff ℝ ∞ (transform g)) (n : ℕ) (q : ℝ) :
    iteratedDeriv n (transform (window g w)) q =
      (Real.sqrt w * w ^ n) • iteratedDeriv n (transform g) (w*q) := by
  have he : transform (window g w) = (Real.sqrt w) • (fun q => transform g (w*q)) :=
    funext fun t => transform_window g hw t
  rw [he, iteratedDeriv_const_smul, iteratedDeriv_comp_const_smul (h.of_le (by exact_mod_cast le_top)),
    smul_smul]
  have hn : ContDiff ℝ n (transform g) := h.of_le (by exact_mod_cast le_top)
  exact (hn.comp (contDiff_const.mul contDiff_id)).contDiffAt

/-- Exact squared Lebesgue norm dilation for every fixed hard-price derivative. -/
theorem derivative_square_window (g : ℝ → ℝ) {w : ℝ} (hw : 0 < w)
    (h : ContDiff ℝ ∞ (transform g)) (n : ℕ) :
    (∫ q, ‖iteratedDeriv n (transform (window g w)) q‖ ^ 2) =
      w ^ (2*n) * ∫ q, ‖iteratedDeriv n (transform g) q‖ ^ 2 := by
  let F (q : ℝ) := ‖iteratedDeriv n (transform g) q‖ ^ 2
  have he (q : ℝ) : ‖iteratedDeriv n (transform (window g w)) q‖ ^ 2 =
      (Real.sqrt w * w ^ n) ^ 2 * F (w*q) := by
    rw [iteratedDeriv_transform_window g hw h, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow]
  simp_rw [he, integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_nonneg (inv_nonneg.mpr hw.le), smul_eq_mul]
  simp only [F]
  have ha : (Real.sqrt w * w ^ n) ^ 2 * w⁻¹ = w ^ (2*n) := by
    rw [mul_pow, Real.sq_sqrt hw.le, ← pow_mul, mul_comm n 2, mul_comm w, mul_assoc,
      mul_inv_cancel₀ hw.ne', mul_one]
  rw [← mul_assoc, ha]


private abbrev cycles : ℝ := 2 * Real.pi
private theorem cycles_pos : 0 < cycles := by unfold cycles; positivity

private def seedFourier (g : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℂ) :=
  𝓕 (g.postcompCLM Complex.ofRealCLM)

private def frequencyRescale : ℝ ≃L[ℝ] ℝ :=
  (LinearEquiv.smulOfNeZero ℝ ℝ cycles⁻¹ (inv_ne_zero cycles_pos.ne') : ℝ ≃ₗ[ℝ] ℝ).toContinuousLinearEquiv

/-- The physical window transform belongs to the ordinary Schwartz space in
the frequency coordinate of the hard row. -/
def transformedSeed (g : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℂ) :=
  prefactor • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ frequencyRescale (seedFourier g)

theorem transformedSeed_apply (g : 𝓢(ℝ, ℝ)) (q : ℝ) :
    transformedSeed g q = transform g q := by
  rw [transformedSeed, transform_eq_fourier]
  change prefactor • seedFourier g (cycles⁻¹ * q) = _
  rw [← div_eq_inv_mul]
  rfl

/-- Plancherel in the physical frequency convention, including the
((2pi)^{-1/2}) constant. -/
theorem transform_square (g : 𝓢(ℝ, ℝ)) :
    (∫ q, ‖transform g q‖ ^ 2) = ∫ z, g z ^ 2 := by
  have hK : prefactor ^ 2 * cycles = 1 := by
    rw [show prefactor = (Real.sqrt cycles)⁻¹ from rfl, inv_pow, Real.sq_sqrt cycles_pos.le,
      inv_mul_cancel₀ cycles_pos.ne']
  have he (q : ℝ) : ‖transform g q‖ ^ 2 = prefactor^2 * ‖seedFourier g (cycles⁻¹ * q)‖ ^ 2 := by
    rw [transform_eq_fourier, div_eq_inv_mul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    rfl
  calc
    _ = prefactor ^ 2 * ∫ q, ‖seedFourier g (cycles⁻¹*q)‖ ^ 2 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ he)
    _ = ∫ q, ‖seedFourier g q‖ ^ 2 := by
      rw [Measure.integral_comp_inv_mul_left (fun q => ‖seedFourier g q‖ ^ 2),
        abs_of_pos cycles_pos, smul_eq_mul, ← mul_assoc, hK, one_mul]
    _ = _ := by
      simpa only [seedFourier, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.norm_real,
        Real.norm_eq_abs, sq_abs] using SchwartzMap.integral_norm_sq_fourier (g.postcompCLM Complex.ofRealCLM)

private theorem powerMoment_integrable (g : 𝓢(ℝ, ℝ)) (m : ℕ) :
    Integrable (fun q => |q| ^ m * ‖transform g q‖ ^ 2) := by
  let u := transformedSeed g
  have hu : ∀ q, u q = transform g q := transformedSeed_apply g
  obtain ⟨M, _, hM⟩ := u.decay 0 0
  have hbound (q : ℝ) : ‖u q‖ ≤ M := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hM q
  have hi := (u.integrable_pow_mul volume m).mul_const M
  apply hi.mono'
  · have h : Continuous (fun q : ℝ => |q| ^ m * ‖u q‖ ^ 2) := by fun_prop
    simpa only [hu] using h.aestronglyMeasurable
  · exact ae_of_all _ fun q => by
      rw [← hu, Real.norm_of_nonneg (by positivity)]
      change |q| ^ m * ‖u q‖ ^ 2 ≤ (‖q‖ ^ m * ‖u q‖) * M
      rw [Real.norm_eq_abs, pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbound q) (by positivity)

/-- The tail of the squared normalized window has the exact dilation. -/
theorem window_tail_eq (g : ℝ → ℝ) {w δ : ℝ} (hw : 0 < w) :
    (∫ q in {q : ℝ | δ ≤ |q|}, ‖transform (window g w) q‖ ^ 2) =
      ∫ q in {q : ℝ | w * δ ≤ |q|}, ‖transform g q‖ ^ 2 := by
  let E (v : ℝ) := {q : ℝ | v ≤ |q|}
  have hm (v : ℝ) : MeasurableSet (E v) := measurableSet_le measurable_const continuous_abs.measurable
  let F := (E (w*δ)).indicator (fun q => ‖transform g q‖ ^ 2)
  have he (q : ℝ) :
      (E δ).indicator (fun q => ‖transform (window g w) q‖ ^ 2) q = w * F (w*q) := by
    have hmem : w*q ∈ E (w*δ) ↔ q ∈ E δ := by
      change w*δ ≤ |w*q| ↔ δ ≤ |q|
      rw [abs_mul, abs_of_pos hw, mul_le_mul_iff_right₀ hw]
    by_cases hm' : q ∈ E δ
    · rw [Set.indicator_of_mem hm']
      change ‖transform (window g w) q‖ ^ 2 = w * (E (w*δ)).indicator _ (w*q)
      rw [Set.indicator_of_mem (hmem.mpr hm'), transform_window g hw, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hw.le]
    · rw [Set.indicator_of_notMem hm']
      change 0 = w * (E (w*δ)).indicator _ (w*q)
      rw [Set.indicator_of_notMem (fun he => hm' (hmem.mp he)), mul_zero]
  change (∫ q in E δ, _) = ∫ q in E (w*δ), _
  rw [← integral_indicator (hm δ), ← integral_indicator (hm (w*δ))]
  simp_rw [he, integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hw),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
  rfl

/-- For the prescribed width (sqrt r), the mass lost by restoring
(|d-eta|le r^{-1/4}/2) is rapid at every fixed polynomial order. -/
theorem restored_window_tail (g : 𝓢(ℝ, ℝ)) (N : ℕ) :
    ∃ C ≥ 0, ∀ {r : ℝ}, 0 < r →
      (∫ q in {q : ℝ | r ^ (-1/4 : ℝ) / 2 ≤ |q|},
        ‖transform (window g (Real.sqrt r)) q‖ ^ 2) ≤ C / r ^ N := by
  let M := ∫ q, |q| ^ (4*N) * ‖transform g q‖ ^ 2
  have hM : 0 ≤ M := integral_nonneg fun _ => by positivity
  refine ⟨2 ^ (4*N) * M, by positivity, fun {r} hr => ?_⟩
  let a := r ^ (1/4 : ℝ) / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have harg : Real.sqrt r * (r ^ (-1/4 : ℝ) / 2) = a := by
    rw [Real.sqrt_eq_rpow, ← mul_div_assoc, ← Real.rpow_add hr]
    congr 1
    norm_num
  rw [window_tail_eq g (Real.sqrt_pos.2 hr), harg]
  have hTest : MeasurableSet {q : ℝ | a ≤ |q|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hI : Integrable (fun q => ‖transform g q‖ ^ 2) := by
    simpa only [pow_zero, one_mul] using powerMoment_integrable g 0
  have hUpper :
      (∫ q in {q : ℝ | a ≤ |q|}, ‖transform g q‖ ^ 2) ≤ a⁻¹ ^ (4*N) * M := by
    rw [← integral_indicator hTest, ← integral_const_mul]
    apply integral_mono (hI.indicator hTest) ((powerMoment_integrable g (4*N)).const_mul _)
    intro q
    by_cases hq : a ≤ |q|
    · rw [Set.indicator_of_mem (show q ∈ {q' : ℝ | a ≤ |q'|} from hq)]
      have hd : a⁻¹ ^ (4*N) * |q| ^ (4*N) ≥ 1 := by
        have hh : 1 ≤ a⁻¹ * |q| := by
          rw [inv_mul_eq_div, le_div_iff₀ ha, one_mul]
          exact hq
        rw [← mul_pow]
        simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hh (4*N)
      calc
        _ ≤ ((a⁻¹ ^ (4*N) * |q| ^ (4*N)) * ‖transform g q‖ ^ 2) :=
          le_mul_of_one_le_left (sq_nonneg _) hd
        _ = _ := by ring
    · rw [Set.indicator_of_notMem (show q ∉ {q' : ℝ | a ≤ |q'|} from hq)]
      positivity
  refine hUpper.trans_eq ?_
  have hrpow : (r ^ (1/4 : ℝ)) ^ (4*N) = r ^ N := by
    calc
      _ = r ^ ((1/4 : ℝ) * ((4*N : ℕ) : ℝ)) := by rw [Real.rpow_mul hr.le, Real.rpow_natCast]
      _ = _ := by
        rw [show (1/4 : ℝ) * ((4*N : ℕ) : ℝ) = (N : ℝ) by push_cast; ring, Real.rpow_natCast]
  dsimp [a]
  rw [inv_pow, div_pow, inv_div, hrpow]
  ring

end QG.Scalar.Binding.PressureHardWindow
