import QG.Scalar.BlackHoles.Binding.Pressure.PressureLatePriceJets
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Uniform Fourier tails of the late multiplier on the fixed filling collar. -/

noncomputable section

open Function MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open scoped BigOperators ContDiff FourierTransform SchwartzMap

namespace QG.Scalar.Binding.PressureLatePriceTail

open PressureLatePriceJets
open private extendedMultiplier extendedMultiplier_smooth extendedMultiplier_eq
  extendedMultiplier_uniform jetProduct jetProduct_nonneg mul_jet_le scale_one_le
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureLatePriceJets

variable {b : Radius}

/-- The literal late price multiplier on a fixed smooth scaled filling collar. -/
def collarProfile (χ : 𝓢(ℝ, ℂ)) (p : Body.Calibration b) (a : Cell)
    (τ R : ℝ) (j : ℕ) (v : ℝ) (u : ℝ) : ℂ :=
  χ u * scaledMultiplier p a τ R j v u

private theorem collarProfile_eq (χ : 𝓢(ℝ, ℂ)) (hχ : support χ ⊆ Icc (-1 : ℝ) 1)
    (p : Body.Calibration b) (a : Cell) (ha : 0 < a.scaleIndex) (τ R : ℝ)
    (hw : relativeWidth p a τ ≤ 1 / 8) (j : ℕ) (v : ℝ) :
    collarProfile χ p a τ R j v = fun u => χ u * extendedMultiplier p a τ R j v u := by
  funext u
  by_cases hu : u ∈ Icc (-1 : ℝ) 1
  · rw [collarProfile, extendedMultiplier_eq p a ha τ R hw j v]
    exact (abs_le.mpr hu).trans (by norm_num)
  · have hz : χ u = 0 := notMem_support.mp fun hn => hu (hχ hn)
    simp [collarProfile, hz]

private theorem collarProfile_support (χ : 𝓢(ℝ, ℂ)) (hχ : support χ ⊆ Icc (-1 : ℝ) 1)
    (p : Body.Calibration b) (a : Cell) (τ R : ℝ) (j : ℕ) (v : ℝ) :
    tsupport (collarProfile χ p a τ R j v) ⊆ Icc (-1 : ℝ) 1 := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  by_contra hn
  exact (mem_support.mp hu) (by simp [collarProfile, notMem_support.mp (fun h => hn (hχ h))])

private def collarSchwartz (χ : 𝓢(ℝ, ℂ)) (hχ : support χ ⊆ Icc (-1 : ℝ) 1)
    (p : Body.Calibration b) (a : Cell) (ha : 0 < a.scaleIndex) (τ R : ℝ)
    (hw : relativeWidth p a τ ≤ 1 / 8) (j : ℕ) (v : ℝ) : 𝓢(ℝ, ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (subset_closure.trans (collarProfile_support χ hχ p a τ R j v))).toSchwartzMap
    (by rw [collarProfile_eq χ hχ p a ha τ R hw j v]
        exact (χ.smooth ⊤).mul (extendedMultiplier_smooth p a τ R j v))

private theorem collarProfile_jet (χ : 𝓢(ℝ, ℂ)) (hχ : support χ ⊆ Icc (-1 : ℝ) 1)
    (p : Body.Calibration b) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧ ∀ (a : Cell), 0 < a.scaleIndex →
      ∀ τ ≤ 1 / 2048, ∀ R > 0, a.scale ≤ A * R → relativeWidth p a τ ≤ 1 / 8 →
      ∀ j ≤ 2, ∀ v ∈ Icc (0 : ℝ) 1, ∀ n u,
        ‖iteratedFDeriv ℝ n (collarProfile χ p a τ R j v) u‖ ≤ K n := by
  obtain ⟨M, hM₀, hM⟩ := extendedMultiplier_uniform p hA
  choose B hB using fun n => χ.decay' 0 n
  have hB₀ (n : ℕ) : 0 ≤ B n :=
    (mul_nonneg (pow_nonneg (norm_nonneg (0 : ℝ)) _) (norm_nonneg _)).trans (hB n 0)
  refine ⟨jetProduct B M, jetProduct_nonneg hB₀ hM₀, ?_⟩
  intro a ha τ hτ R hR hscale hw j hj v hv n u
  rw [collarProfile_eq χ hχ p a ha τ R hw j v, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  apply mul_jet_le χ (extendedMultiplier p a τ R j v) (χ.smooth ⊤)
    (extendedMultiplier_smooth p a τ R j v)
  · intro i
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    change ‖iteratedFDeriv ℝ i χ.toFun u‖ ≤ B i
    simpa only [pow_zero, one_mul] using hB i u
  · exact fun i => hM a ha τ hτ R hR hscale hw j hj v hv i u

private theorem integrable_iteratedFDeriv_le {f : ℝ → ℂ} (n : ℕ)
    (hq : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Icc (-1 : ℝ) 1)
    {K : ℝ} (hK : ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ K) :
    ∫ x, ‖iteratedFDeriv ℝ n f x‖ ≤ 2 * K := by
  have hi := (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (subset_closure.trans hs)).toSchwartzMap hq |>.integrable_pow_mul_iteratedFDeriv volume 0 n
  change Integrable (fun x => ‖x‖ ^ (0 : ℕ) * ‖iteratedFDeriv ℝ n f x‖) at hi
  have hInt : Integrable (fun x => ‖iteratedFDeriv ℝ n f x‖) :=
    by simpa only [pow_zero, one_mul] using hi
  have hzero (x : ℝ) (hx : x ∉ Icc (-1 : ℝ) 1) : iteratedFDeriv ℝ n f x = 0 :=
    notMem_support.mp fun h => hx (hs (support_iteratedFDeriv_subset n h))
  calc
    _ = ∫ x in Icc (-1 : ℝ) 1, ‖iteratedFDeriv ℝ n f x‖ := by
      rw [← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ Icc (-1 : ℝ) 1
        · simp [hx]
        · simp [hx, hzero x hx]
    _ ≤ ∫ _x in Icc (-1 : ℝ) 1, K :=
      setIntegral_mono_on hInt.integrableOn (integrableOn_const (by simp))
        measurableSet_Icc fun x _ => hK x
    _ = 2 * K := by
      rw [integral_const, measureReal_restrict_apply_univ, measureReal_def, Real.volume_Icc]
      norm_num [smul_eq_mul]

/-- Integration by parts gives polynomial decay of each order with constants
uniform in the cell, its price, and the time of the inserted multiplier. -/
theorem collarFourier_uniform (χ : 𝓢(ℝ, ℂ)) (hχ : support χ ⊆ Icc (-1 : ℝ) 1)
    (p : Body.Calibration b) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧ ∀ (a : Cell), 0 < a.scaleIndex →
      ∀ τ ≤ 1 / 2048, ∀ R > 0, a.scale ≤ A * R → relativeWidth p a τ ≤ 1 / 8 →
      ∀ j ≤ 2, ∀ v ∈ Icc (0 : ℝ) 1, ∀ n ξ,
        |ξ| ^ n * ‖𝓕 (collarProfile χ p a τ R j v) ξ‖ ≤ K n := by
  obtain ⟨C, hC₀, hC⟩ := collarProfile_jet χ hχ p hA
  let K (n : ℕ) := (2 : ℝ) ^ n * ∑ i ∈ Finset.range (n + 1), 2 * C i
  refine ⟨K, fun n => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (hC₀ i)), ?_⟩
  intro a ha τ hτ R hR hscale hw j hj v hv n ξ
  let f := collarSchwartz χ hχ p a ha τ R hw j v
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (f := (f : ℝ → ℂ))
    (K := 0) (N := ⊤) (k := 0) (n := n) (f.smooth _)
    (fun k l _ _ => f.integrable_pow_mul_iteratedFDeriv volume k l) (by simp) (by simp) ξ
  change |ξ| ^ n * ‖𝓕 (f : ℝ → ℂ) ξ‖ ≤ K n
  simp only [Real.norm_eq_abs ξ, norm_iteratedFDeriv_zero, pow_zero, one_mul,
    Nat.cast_zero, mul_zero, zero_add, Finset.range_one, Finset.singleton_product,
    Finset.sum_map, K] at h ⊢
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  change (∫ x, ‖x‖ ^ (0 : ℕ) * ‖iteratedFDeriv ℝ i (f : ℝ → ℂ) x‖) ≤ 2 * C i
  simp only [pow_zero, one_mul]
  exact integrable_iteratedFDeriv_le i (f.smooth ⊤) (collarProfile_support χ hχ p a τ R j v)
    (hC a ha τ hτ R hR hscale hw j hj v hv i)

/-- The exact Fourier scaling for the evolution convention `exp(i t a D_c)`.
Mathlib's Fourier coordinate uses the factor `2π`. -/
def timeScale (a : Cell) (τ : ℝ) : ℝ := a.scale * fillingWidth a τ / (2 * Real.pi)

theorem timeScale_eq (a : Cell) (ha : 0 < a.scaleIndex) (τ : ℝ) :
    timeScale a τ = a.scale ^ (2 * τ) / (2 * Real.pi) := by
  have h : 0 < a.scale := lt_of_lt_of_le zero_lt_one (scale_one_le a ha)
  rw [timeScale, fillingWidth]
  congr 1
  calc
    _ = a.scale ^ (1 : ℝ) * a.scale ^ (-1 + 2 * τ : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add h]; congr 1; ring

/-- Centered comoving-time Fourier density, normalized exactly as a
change of variables in the inverse Fourier integral. -/
def comovingKernel (a : Cell) (τ : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (timeScale a τ : ℂ) * 𝓕 f (timeScale a τ * t)


/-- Fourier inversion in the comoving time variable gives the original
collar profile. Its phase acts on (D_c-E_z=sigma u). -/
theorem comovingKernel_inverse (a : Cell) (ha : 0 < a.scaleIndex) (τ : ℝ) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    (∫ t, Complex.exp (↑(t * a.scale * (fillingWidth a τ * u)) * Complex.I) *
      comovingKernel a τ f t) = f u := by
  let d := timeScale a τ
  have hd : 0 < d := by
    change 0 < timeScale a τ
    rw [timeScale_eq a ha]
    exact div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (scale_one_le a ha)) _) (by positivity)
  let g (ξ : ℝ) := Complex.exp (↑(2 * Real.pi * (ξ * u)) * Complex.I) * 𝓕 (f : ℝ → ℂ) ξ
  have h (t : ℝ) :
      Complex.exp (↑(t * a.scale * (fillingWidth a τ * u)) * Complex.I) *
        comovingKernel a τ f t = d * g (d * t) := by
    have he : t * a.scale * (fillingWidth a τ * u) = 2 * Real.pi * ((d * t) * u) := by
      dsimp [d, timeScale]
      field_simp
    rw [he]
    simp only [comovingKernel, d, g]
    ring
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hd)]
  change (d : ℂ) * ((d⁻¹ : ℝ) • ∫ ξ, g ξ) = _
  rw [Complex.real_smul]
  push_cast
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hd', one_mul]
  calc
    _ = (𝓕⁻ (𝓕 (f : ℝ → ℂ))) u := by
      rw [Real.fourierInv_eq']
      simp [g, RCLike.inner_apply, mul_comm u]
    _ = f u := by
      rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
        FourierTransform.fourierInv_fourier_eq]

private theorem measurable_tail (q : ℝ) : MeasurableSet {x : ℝ | q ≤ |x|} :=
  (isClosed_le continuous_const continuous_abs).measurableSet

/-- The exact (L^1) Fourier tail after change to comoving time. -/
theorem comovingKernel_tail_eq (a : Cell) (ha : 0 < a.scaleIndex) (τ ρ : ℝ) (f : ℝ → ℂ) :
    ∫ t in {t : ℝ | ρ ≤ |t|}, ‖comovingKernel a τ f t‖ =
      ∫ ξ in {ξ : ℝ | timeScale a τ * ρ ≤ |ξ|}, ‖𝓕 f ξ‖ := by
  let d := timeScale a τ
  have hd : 0 < d := by
    dsimp [d]
    rw [timeScale_eq a ha]
    exact div_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (scale_one_le a ha)) _)
      (by positivity)
  let g (ξ : ℝ) := {ξ : ℝ | d * ρ ≤ |ξ|}.indicator (fun x => ‖𝓕 f x‖) ξ
  rw [← integral_indicator (measurable_tail ρ), ← integral_indicator (measurable_tail (d * ρ))]
  change _ = ∫ x, g x
  have h (t : ℝ) :
      {t : ℝ | ρ ≤ |t|}.indicator (fun t => ‖comovingKernel a τ f t‖) t =
        d * g (d * t) := by
    have he : d * ρ ≤ |d * t| ↔ ρ ≤ |t| := by
      rw [abs_mul, abs_of_pos hd, mul_le_mul_iff_right₀ hd]
    by_cases ht : ρ ≤ |t|
    · have ht₁ : t ∈ {t : ℝ | ρ ≤ |t|} := ht
      have ht₂ : d * t ∈ {ξ : ℝ | d * ρ ≤ |ξ|} := he.mpr ht
      rw [indicator_of_mem ht₁, show g (d * t) = ‖𝓕 f (d * t)‖ from
          indicator_of_mem ht₂ _, comovingKernel, norm_mul, Complex.norm_real]
      rw [Real.norm_of_nonneg (show 0 ≤ timeScale a τ from hd.le)]
    · have ht₁ : t ∉ {t : ℝ | ρ ≤ |t|} := ht
      have ht₂ : d * t ∉ {ξ : ℝ | d * ρ ≤ |ξ|} := he.not.mpr ht
      rw [indicator_of_notMem ht₁, show g (d * t) = 0 from
          indicator_of_notMem ht₂ _, mul_zero]
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hd), ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]


/-- All fixed absolute moments of the Fourier kernel are uniformly bounded
before changing to comoving time. -/
theorem collarFourier_moment_uniform (χ : 𝓢(ℝ, ℂ)) (hχ : support χ ⊆ Icc (-1 : ℝ) 1)
    (p : Body.Calibration b) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧ ∀ (a : Cell), 0 < a.scaleIndex →
      ∀ τ ≤ 1 / 2048, ∀ R > 0, a.scale ≤ A * R → relativeWidth p a τ ≤ 1 / 8 →
      ∀ j ≤ 2, ∀ v ∈ Icc (0 : ℝ) 1, ∀ n,
        (∫ ξ, |ξ| ^ n * ‖𝓕 (collarProfile χ p a τ R j v) ξ‖) ≤ K n := by
  obtain ⟨C, hC₀, hC⟩ := collarFourier_uniform χ hχ p hA
  let g (ξ : ℝ) := (1 + |ξ|) ^ (-(2 : ℝ))
  have hg : Integrable g := by
    simpa only [g, Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp))
  let D (n : ℕ) := 4 * (C 0 + C (n + 2))
  have hD (n : ℕ) : 0 ≤ D n :=
    mul_nonneg (by norm_num) (add_nonneg (hC₀ _) (hC₀ _))
  refine ⟨fun n => D n * ∫ ξ, g ξ, fun n => mul_nonneg (hD n)
    (integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _), ?_⟩
  intro a ha τ hτ R hR hscale hw j hj v hv n
  let f := collarSchwartz χ hχ p a ha τ R hw j v
  have hfI : Integrable (fun ξ : ℝ => |ξ| ^ n *
      ‖𝓕 (collarProfile χ p a τ R j v) ξ‖) := by
    simpa only [Real.norm_eq_abs, SchwartzMap.fourier_coe] using (𝓕 f).integrable_pow_mul volume n
  change _ ≤ D n * (∫ ξ, g ξ)
  rw [← integral_const_mul]
  apply integral_mono hfI (hg.const_mul _)
  intro ξ
  have h0 := hC a ha τ hτ R hR hscale hw j hj v hv 0 ξ
  have hN := hC a ha τ hτ R hR hscale hw j hj v hv (n + 2) ξ
  simp only [pow_zero, one_mul] at h0
  simpa only [D, g, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num, Nat.cast_ofNat] using
    (pow_mul_le_of_le_of_pow_mul_le (k := n) (l := 2) (abs_nonneg ξ)
      (norm_nonneg (𝓕 (collarProfile χ p a τ R j v) ξ)) h0 hN)

private theorem tail_le_moment (f : 𝓢(ℝ, ℂ)) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    (∫ ξ in {ξ : ℝ | q ≤ |ξ|}, ‖(𝓕 f) ξ‖) ≤
      q⁻¹ ^ n * (∫ ξ, |ξ| ^ n * ‖(𝓕 f) ξ‖) := by
  have hInt : Integrable (fun ξ : ℝ => |ξ| ^ n * ‖(𝓕 f) ξ‖) := by
    simpa only [Real.norm_eq_abs] using (𝓕 f).integrable_pow_mul volume n
  calc
    _ ≤ ∫ ξ in {ξ : ℝ | q ≤ |ξ|}, q⁻¹ ^ n * (|ξ| ^ n * ‖(𝓕 f) ξ‖) := by
      apply setIntegral_mono_on (𝓕 f).integrable.norm.integrableOn
        (hInt.const_mul _).integrableOn (measurable_tail q)
      intro ξ hξ
      have hpow : q ^ n ≤ |ξ| ^ n := pow_le_pow_left₀ hq.le hξ _
      calc
        _ = q⁻¹ ^ n * (q ^ n * ‖(𝓕 f) ξ‖) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq.ne', one_pow, one_mul]
        _ ≤ _ := by gcongr
    _ ≤ ∫ ξ, q⁻¹ ^ n * (|ξ| ^ n * ‖(𝓕 f) ξ‖) :=
      setIntegral_le_integral (hInt.const_mul _) (Filter.Eventually.of_forall fun _ => by positivity)
    _ ≤ _ := by rw [integral_const_mul]

/-- Any fixed exterior comoving-time collar has a rapid (L^1) tail,
including after restoration of the factor `R^j`. The two scale comparisons
make explicit the occupied-cell restriction. -/
theorem compensated_comovingTail (χ : 𝓢(ℝ, ℂ)) (hχ : support χ ⊆ Icc (-1 : ℝ) 1)
    (p : Body.Calibration b) {A B τ ρ : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hτ : 0 < τ) (hτmax : τ ≤ 1 / 2048) (hρ : 0 < ρ) (j N : ℕ) (hj : j ≤ 2) :
    ∃ C ≥ 0, ∀ (a : Cell), 0 < a.scaleIndex → ∀ R > 0,
      a.scale ≤ A * R → R ≤ B * a.scale → relativeWidth p a τ ≤ 1 / 8 →
      ∀ v ∈ Icc (0 : ℝ) 1,
        R ^ j * (∫ t in {t : ℝ | ρ ≤ |t|}, ‖comovingKernel a τ (collarProfile χ p a τ R j v) t‖)
          ≤ C * R ^ (-(N : ℝ)) := by
  obtain ⟨M, hM₀, hM⟩ := collarFourier_moment_uniform χ hχ p hA
  obtain ⟨n, hn⟩ := exists_nat_gt (((N : ℝ) + j) / (2 * τ))
  have hn' : (N : ℝ) + j < (2 * τ) * n := by
    have H := (div_lt_iff₀ (show 0 < 2 * τ by positivity)).mp hn
    simpa only [mul_comm (n : ℝ)] using H
  let c := ρ / (2 * Real.pi)
  have hc : 0 < c := by positivity
  let C := (B ^ j * (c⁻¹ ^ n * M n)) * B ^ N
  refine ⟨C, mul_nonneg (mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (hM₀ n))) (by positivity), ?_⟩
  intro a ha R hR hscale hscale' hw v hv
  let f := collarSchwartz χ hχ p a ha τ R hw j v
  have ha₁ := scale_one_le a ha
  have ha₀ : 0 < a.scale := zero_lt_one.trans_le ha₁
  have hq : timeScale a τ * ρ = c * a.scale ^ (2 * τ) := by
    rw [timeScale_eq a ha]
    dsimp [c]
    ring
  have hq₀ : 0 < timeScale a τ * ρ := by
    rw [hq]
    exact mul_pos hc (Real.rpow_pos_of_pos ha₀ _)
  have htail := tail_le_moment f hq₀ n
  simp only [SchwartzMap.fourier_coe] at htail
  change (∫ ξ in {ξ : ℝ | timeScale a τ * ρ ≤ |ξ|}, ‖𝓕 (collarProfile χ p a τ R j v) ξ‖)
    ≤ (timeScale a τ * ρ)⁻¹ ^ n *
      ∫ ξ, |ξ| ^ n * ‖𝓕 (collarProfile χ p a τ R j v) ξ‖ at htail
  have hI : (timeScale a τ * ρ)⁻¹ ^ n = c⁻¹ ^ n * a.scale ^ (-(2 * τ * (n : ℝ))) := by
    rw [hq, mul_inv_rev, mul_pow, mul_comm ((a.scale ^ (2 * τ))⁻¹ ^ n),
      ← Real.rpow_neg ha₀.le (2 * τ),
      ← Real.rpow_natCast (a.scale ^ (-(2 * τ))) n, ← Real.rpow_mul ha₀.le]
    congr 2
    ring
  rw [hI] at htail
  rw [comovingKernel_tail_eq a ha]
  calc
    _ ≤ R ^ j * ((c⁻¹ ^ n * a.scale ^ (-(2 * τ * (n : ℝ)))) * M n) :=
      mul_le_mul_of_nonneg_left (htail.trans (mul_le_mul_of_nonneg_left
        (hM a ha τ hτmax R hR hscale hw j hj v hv n) (by positivity))) (by positivity)
    _ ≤ (B * a.scale) ^ j * ((c⁻¹ ^ n * a.scale ^ (-(2 * τ * (n : ℝ)))) * M n) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hscale' _) (mul_nonneg (by positivity) (hM₀ n))
    _ = (B ^ j * (c⁻¹ ^ n * M n)) * a.scale ^ ((j : ℝ) - 2 * τ * (n : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast a.scale j, sub_eq_add_neg, Real.rpow_add ha₀]
      ring
    _ ≤ (B ^ j * (c⁻¹ ^ n * M n)) * a.scale ^ (-(N : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha₁ (by linarith only [hn']))
        (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hM₀ n)))
    _ ≤ (B ^ j * (c⁻¹ ^ n * M n)) * (R / B) ^ (-(N : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (div_pos hR hB)
          ((div_le_iff₀ hB).mpr (by simpa only [mul_comm a.scale B] using hscale'))
          (neg_nonpos.mpr (Nat.cast_nonneg N)))
        (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hM₀ n)))
    _ = C * R ^ (-(N : ℝ)) := by
      rw [Real.div_rpow hR.le hB.le, Real.rpow_neg hB.le, div_inv_eq_mul, Real.rpow_natCast]
      dsimp [C]
      ring


private def fillingBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- One fixed energy collar with the half-width plateau and unit support used
by the filling construction. -/
def fixedFillingCollar : 𝓢(ℝ, ℂ) := by
  have hs : HasCompactSupport (fun u : ℝ => ((fillingBump u : ℝ) : ℂ)) := by
    refine HasCompactSupport.intro (K := Icc (-1 : ℝ) 1) isCompact_Icc ?_
    intro u hu
    have hd : 1 ≤ dist u (0 : ℝ) := by
      rw [Real.dist_eq, sub_zero]
      exact le_of_not_ge fun h => hu (abs_le.mp h)
    rw [fillingBump.zero_of_le_dist hd, Complex.ofReal_zero]
  exact HasCompactSupport.toSchwartzMap hs (Complex.ofRealCLM.contDiff.comp fillingBump.contDiff)

theorem fixedFillingCollar_support : support fixedFillingCollar ⊆ Icc (-1 : ℝ) 1 := by
  intro u hu
  by_contra hn
  have hdist : 1 ≤ dist u (0 : ℝ) := by
    rw [Real.dist_eq, sub_zero]
    exact le_of_not_ge fun h => hn (abs_le.mp h)
  exact (mem_support.mp hu) (by
    change ((fillingBump u : ℝ) : ℂ) = 0
    rw [fillingBump.zero_of_le_dist hdist, Complex.ofReal_zero])

theorem fixedFillingCollar_plateau (u : ℝ) (hu : |u| ≤ 1 / 2) :
    fixedFillingCollar u = 1 := by
  have h : u ∈ Metric.closedBall (0 : ℝ) fillingBump.rIn := by
    change dist u (0 : ℝ) ≤ (1 / 2 : ℝ)
    simpa only [Real.dist_eq, sub_zero] using hu
  change ((fillingBump u : ℝ) : ℂ) = 1
  rw [fillingBump.one_of_mem_closedBall h, Complex.ofReal_one]

/-- Exact comoving-time inverse formula for the literal product inserted into
the fixed smooth filling cutoff. -/
theorem collarProfile_inverse (χ : 𝓢(ℝ, ℂ)) (hχ : support χ ⊆ Icc (-1 : ℝ) 1)
    (p : Body.Calibration b) (a : Cell) (ha : 0 < a.scaleIndex) (τ R : ℝ)
    (hw : relativeWidth p a τ ≤ 1 / 8) (j : ℕ) (v u : ℝ) :
    (∫ t, Complex.exp (↑(t * a.scale * (fillingWidth a τ * u)) * Complex.I) *
      comovingKernel a τ (collarProfile χ p a τ R j v) t) = collarProfile χ p a τ R j v u :=
  comovingKernel_inverse a ha τ (collarSchwartz χ hχ p a ha τ R hw j v) u

/-- Restoring (R^j) recovers the unnormalized physical price insertion. -/
theorem collarProfile_restore (χ : 𝓢(ℝ, ℂ)) (p : Body.Calibration b) (a : Cell)
    (τ R : ℝ) (hR : 0 < R) (j : ℕ) (v u : ℝ) :
    (R : ℂ) ^ j * collarProfile χ p a τ R j v u =
      χ u * (scaledPrice p a τ u : ℂ) ^ j *
        Complex.exp (-(v : ℂ) * Complex.I * (scaledPrice p a τ u : ℂ)) := by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [collarProfile, scaledMultiplier_eq]
  calc
    _ = ((R : ℂ) ^ j * (R : ℂ)⁻¹ ^ j) *
        (χ u * (scaledPrice p a τ u : ℂ) ^ j *
          Complex.exp (-(v : ℂ) * Complex.I * (scaledPrice p a τ u : ℂ))) := by ring
    _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hR', one_pow, one_mul]


/-- A factorized filling collar leaves the momentum kernel as a separate
factor. This exact product-measure identity uses no bound on the spatial
kernel, so a fixed (L^1) momentum kernel simply multiplies the tail constant. -/
theorem comovingTail_with_momentum {V : Type*} [MeasurableSpace V] (μ : Measure V)
    [SFinite μ] (a : Cell) (τ ρ : ℝ) (f : ℝ → ℂ) (g : V → ℂ) :
    (∫ z : ℝ × V, ‖comovingKernel a τ f z.1 * g z.2‖
      ∂((volume.restrict {t : ℝ | ρ ≤ |t|}).prod μ)) =
      (∫ t in {t : ℝ | ρ ≤ |t|}, ‖comovingKernel a τ f t‖) * ∫ y, ‖g y‖ ∂μ := by
  simp_rw [norm_mul]
  exact integral_prod_mul (fun t : ℝ => ‖comovingKernel a τ f t‖) (fun y : V => ‖g y‖)

end QG.Scalar.Binding.PressureLatePriceTail
