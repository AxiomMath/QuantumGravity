import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingFinalWindow
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOrbitIntegral
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Fourier synthesis of the literal smooth filling window in the original
four-charge resolution. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Binding.PressureFillingWindowFourier

open PressureFillingEnergyFilter (bodyEnergy)
open PressureFillingFinalWindow (bodySpatial windowSymbol windowSymbol_bb windowOp)
open PressureFillingOrbitIntegral
open PressureFillingNeutralSpectral (momentumFrequency translation)
open PressureFillingSmoothCut (energyMomentumMask energyMomentumMask_smooth
  energyMomentumMask_support)
open private plateau from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSmoothCut

/-- Euclidean Fourier coordinates for energy and Cartesian momentum. -/
abbrev FourierFour := WithLp 2 Four

private def scaledCharge (c : Constants) (e σ : ℝ) (q : Four) : FourierFour :=
  WithLp.toLp 2 ((bodyEnergy c q - e) / σ, σ⁻¹ • ((2 * Real.pi) • momentumFrequency (c := c) q))

private def unitMask (z : FourierFour) : ℂ :=
  (energyMomentumMask 0 1 (WithLp.ofLp z) : ℂ)

private theorem unitMask_compact : HasCompactSupport unitMask := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : FourierFour) 2)
  intro z hz
  have hz' : WithLp.ofLp z ∈ Function.support (energyMomentumMask 0 1) := by
    intro h
    exact hz (by simp [unitMask, h])
  have h := energyMomentumMask_support zero_lt_one hz'
  change |z.fst - 0| < 1 ∧ ‖z.snd‖ < 1 at h
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have hf : ‖z.fst‖ < 1 := by simpa only [sub_zero, Real.norm_eq_abs] using h.1
  nlinarith [norm_nonneg z.fst, norm_nonneg z.snd, h.2]

private def profile : 𝓢(FourierFour, ℂ) :=
  unitMask_compact.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ((energyMomentumMask_smooth 0 1).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space3).contDiff))

/-- A single Schwartz kernel suffices for every centre and window radius. -/
def windowKernel : 𝓢(FourierFour, ℂ) := 𝓕 profile

private theorem profile_scaled (c : Constants) (e : ℝ) {σ : ℝ} (hσ : 0 < σ) (q : Four) :
    profile (scaledCharge c e σ q) = windowSymbol c e σ q := by
  change unitMask (scaledCharge c e σ q) = _
  simp only [unitMask, scaledCharge, WithLp.ofLp_toLp, windowSymbol, bodySpatial, energyMomentumMask,
    sub_zero, plateau, one_pow, inv_one, one_mul,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le), mul_pow, inv_pow, div_eq_inv_mul]

/-- The common comoving offset, with time first and spatial shift
second. The free orbit uses the opposite sign on its spatial coordinate. -/
def windowOffset (A σ : ℝ) (z : FourierFour) : FourierFour :=
  (2 * Real.pi / (A * σ)) • z

/-- The physical translation parameter for the original free orbit. -/
def windowAddress (c : Constants) (A σ : ℝ) (z : FourierFour) : Four :=
  ((A * c.length) * (windowOffset A σ z).fst, (-(A * c.length)) • (windowOffset A σ z).snd)

private def centrePhase (e σ : ℝ) (z : FourierFour) : ℂ :=
  Complex.exp (Complex.I * ((-(2 * Real.pi * z.fst * e / σ) : ℝ) : ℂ))

private theorem centrePhase_norm (e σ : ℝ) (z : FourierFour) : ‖centrePhase e σ z‖ = 1 := by
  rw [centrePhase, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem address_eq (c : Constants) {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ)
    (z : FourierFour) :
    windowAddress c A σ z =
      ((2 * Real.pi * c.length / σ) * z.fst, (-(2 * Real.pi * c.length / σ)) • z.snd) := by
  have h : A * c.length * (2 * Real.pi / (A * σ)) = 2 * Real.pi * c.length / σ := by
    field_simp
  unfold windowAddress windowOffset
  simp only [WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul, smul_smul, ← mul_assoc, neg_mul, h]

/-- The phase from the affine energy centre is the only scalar
factor beyond the original translation character. -/
theorem mask_phase_eq (c : Constants) (e : ℝ) {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ)
    (z : FourierFour) (q : Four) :
    Complex.exp ((2 * Real.pi * ⟪z, scaledCharge c e σ q⟫_ℝ : ℝ) * Complex.I) =
      centrePhase e σ z * character c.hbar (windowAddress c A σ z) q := by
  rw [centrePhase, character, ← Complex.exp_add, address_eq c hA hσ]
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := (by positivity : 0 < 2 * Real.pi).ne'
  have hp : (2 * Real.pi) • momentumFrequency (c := c) q = (c.length / c.hbar) • q.2 := by
    rw [momentumFrequency, smul_smul, mul_div_cancel₀ _ hπ]
  have he : 2 * Real.pi * ⟪z, scaledCharge c e σ q⟫_ℝ =
      -(2 * Real.pi * z.fst * e / σ) +
      (((2 * Real.pi * c.length / σ) * z.fst) * q.1 -
        ⟪(-(2 * Real.pi * c.length / σ)) • z.snd, q.2⟫_ℝ) / c.hbar := by
    rw [WithLp.prod_inner_apply]
    change 2 * Real.pi * (⟪z.fst, (bodyEnergy c q - e) / σ⟫_ℝ +
      ⟪z.snd, σ⁻¹ • ((2 * Real.pi) • momentumFrequency (c := c) q)⟫_ℝ) = _
    have hr (u v : ℝ) : ⟪u, v⟫_ℝ = v * u := rfl
    simp only [hp, bodyEnergy, real_inner_smul_left, real_inner_smul_right, hr]
    field_simp
    ring
  rw [he]
  congr 1
  push_cast
  ring

theorem windowSymbol_fourier (c : Constants) (e : ℝ) {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ)
    (q : Four) :
    windowSymbol c e σ q = ∫ z, (centrePhase e σ z * windowKernel z) *
      character c.hbar (windowAddress c A σ z) q := by
  rw [← profile_scaled c e hσ]
  have hi : 𝓕⁻ windowKernel = profile := FourierTransform.fourierInv_fourier_eq profile
  rw [← hi]
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    rw [mask_phase_eq c e hA hσ, smul_eq_mul]
    ac_rfl

private def windowWeight (e σ : ℝ) (z : FourierFour) : ℂ :=
  centrePhase e σ z * windowKernel z

private theorem windowWeight_continuous (e σ : ℝ) : Continuous (windowWeight e σ) := by
  have h : Continuous (centrePhase e σ) := by
    unfold centrePhase
    fun_prop
  exact h.mul windowKernel.continuous

private theorem windowWeight_norm (e σ : ℝ) (z : FourierFour) :
    ‖windowWeight e σ z‖ = ‖windowKernel z‖ := by
  rw [windowWeight, norm_mul, centrePhase_norm, one_mul]

private theorem integrable_windowWeight (e σ : ℝ) : Integrable (windowWeight e σ) :=
  windowKernel.integrable.mono (windowWeight_continuous e σ).aestronglyMeasurable
    (ae_of_all _ fun z => le_of_eq (windowWeight_norm e σ z))

private theorem windowAddress_continuous (c : Constants) (A σ : ℝ) :
    Continuous (windowAddress c A σ) := by
  unfold windowAddress windowOffset
  fun_prop

variable {c : Constants} (x : Realized c)

/-- The vector-valued integrand with common comoving time and translation. -/
def windowIntegrand (e A σ : ℝ) (v : x.H.E) (z : FourierFour) : x.H.E :=
  orbitIntegrand x (windowAddress c A σ) (windowWeight e σ) v z

/-- The same orbit is the physical free flight at time
`-(A * c.length) * τ` and the previously installed spatial translation
at `A • y`, where `(τ,y)` is the comoving offset. -/
theorem windowOrbit_split (A σ : ℝ) (z : FourierFour) (v : x.H.E) :
    (freeOrbit x.F c.quantum).V (windowAddress c A σ z) v =
      translation x (A • (windowOffset A σ z).snd)
        (x.F.free (-(A * c.length * (windowOffset A σ z).fst)) v) := by
  let y := (windowOffset A σ z).snd
  let t := A * c.length * (windowOffset A σ z).fst
  have hAddr : windowAddress c A σ z = (0, (-c.length) • (A • y)) + (t, 0) := by
    simp only [windowAddress, Prod.mk_add_mk, zero_add, add_zero, smul_smul, neg_mul, y, t]
    rw [mul_comm c.length A]
  change translations x.F.charge c.hbar (windowAddress c A σ z) v =
    translations x.F.charge c.hbar (0, (-c.length) • (A • y)) (x.F.free (-t) v)
  rw [hAddr, ← translations_add, show (t, (0 : Space3)) = (-(-t), 0) by simp,
    translations_time]

theorem windowIntegrand_norm (e A σ : ℝ) (v : x.H.E) (z : FourierFour) :
    ‖windowIntegrand x e A σ v z‖ = ‖windowKernel z‖ * ‖v‖ := by
  rw [windowIntegrand, orbitIntegrand, norm_smul, windowWeight_norm, LinearIsometryEquiv.norm_map]

theorem windowIntegrand_integrable (e A σ : ℝ) (v : x.H.E) :
    Integrable (windowIntegrand x e A σ v) := by
  exact orbitIntegrand_integrable x (windowAddress_continuous c A σ)
    (windowWeight_continuous e σ) (integrable_windowWeight e σ) v

/-- The literal final window is the Bochner integral on the original
carrier with its physical free time and translation. -/
theorem window_fourier (e : ℝ) {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) (v : x.H.E) :
    windowOp x e σ v = ∫ z, windowIntegrand x e A σ v z := by
  exact bounded_eq_orbit_integral x (windowAddress_continuous c A σ)
    (windowWeight_continuous e σ) (integrable_windowWeight e σ)
    (windowSymbol_bb c e σ) (windowSymbol_fourier c e hA hσ) v

/-- The fixed collar for comoving time and spatial offsets. -/
def outsideCollar (A σ ρ : ℝ) : Set FourierFour :=
  {z | ρ ≤ ‖windowOffset A σ z‖}

theorem outsideCollar_measurable (A σ ρ : ℝ) : MeasurableSet (outsideCollar A σ ρ) :=
  measurableSet_le measurable_const (continuous_id.const_smul (2 * Real.pi / (A * σ))).norm.measurable

theorem insideCollar_components {A σ ρ : ℝ} {z : FourierFour}
    (hz : z ∈ (outsideCollar A σ ρ)ᶜ) :
    |(windowOffset A σ z).fst| < ρ ∧ ‖(windowOffset A σ z).snd‖ < ρ := by
  have h : ‖windowOffset A σ z‖ < ρ := lt_of_not_ge hz
  exact ⟨lt_of_le_of_lt (WithLp.norm_fst_le ℝ _) h,
    lt_of_le_of_lt (WithLp.norm_snd_le ℝ _) h⟩

/-- The full integrated vector norm outside the collar is bounded by
every fixed Schwartz moment, with its exact inverse scale. -/
theorem collar_tail_moment (e : ℝ) {A σ ρ : ℝ}
    (hA : 0 < A) (hσ : 0 < σ) (hρ : 0 < ρ) (N : ℕ) (v : x.H.E) :
    (∫ z in outsideCollar A σ ρ, ‖windowIntegrand x e A σ v z‖) ≤
      (2 * Real.pi / (ρ * (A * σ))) ^ N *
        (∫ z, ‖z‖ ^ N * ‖windowKernel z‖) * ‖v‖ := by
  let w := 2 * Real.pi / (ρ * (A * σ))
  have hw : 0 < w := by dsimp [w]; positivity
  have hI : Integrable (fun z => ‖z‖ ^ N * ‖windowKernel z‖) :=
    windowKernel.integrable_pow_mul volume N
  have hG : Integrable (fun z => w ^ N * (‖z‖ ^ N * ‖windowKernel z‖) * ‖v‖) :=
    (hI.const_mul (w ^ N)).mul_const ‖v‖
  calc
    _ ≤ ∫ z in outsideCollar A σ ρ, w ^ N * (‖z‖ ^ N * ‖windowKernel z‖) * ‖v‖ := by
      refine setIntegral_mono_on (windowIntegrand_integrable x e A σ v).norm.integrableOn
        hG.integrableOn (outsideCollar_measurable A σ ρ) fun z hz => ?_
      have hz' : 1 ≤ w * ‖z‖ := by
        change ρ ≤ ‖(2 * Real.pi / (A * σ)) • z‖ at hz
        rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hz
        have ht : 1 ≤ (2 * Real.pi / (A * σ) * ‖z‖) / ρ :=
          (le_div_iff₀ hρ).2 (by simpa only [one_mul] using hz)
        convert ht using 1
        dsimp [w]
        ring
      have hN := pow_le_pow_left₀ zero_le_one hz' N
      rw [one_pow, mul_pow] at hN
      rw [windowIntegrand_norm]
      calc
        _ = 1 * ‖windowKernel z‖ * ‖v‖ := by rw [one_mul]
        _ ≤ (w ^ N * ‖z‖ ^ N) * ‖windowKernel z‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
    _ ≤ ∫ z, w ^ N * (‖z‖ ^ N * ‖windowKernel z‖) * ‖v‖ :=
      setIntegral_le_integral hG (ae_of_all _ fun z => by positivity)
    _ = _ := by rw [integral_mul_const, integral_const_mul]

/-- Any fixed positive power growth of the effective window width gives
arbitrary inverse powers in the integrated norm outside the fixed collar.
The constant is uniform in centre, vector, and the two window scales. -/
theorem collar_tail_rapid {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (p : ℕ) :
    ∃ C ≥ 0, ∀ {R A σ : ℝ}, 1 ≤ R → 0 < A → 0 < σ → R ^ δ ≤ A * σ →
      ∀ (e : ℝ) (v : x.H.E),
        (∫ z in outsideCollar A σ ρ, ‖windowIntegrand x e A σ v z‖) ≤
          (C / R ^ p) * ‖v‖ := by
  let N : ℕ := ⌈(p : ℝ) / δ⌉₊
  let I := ∫ z, ‖z‖ ^ N * ‖windowKernel z‖
  let C := (2 * Real.pi / ρ) ^ N * I
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro R A σ hR hA hσ hg e v
  have hN : (p : ℝ) ≤ δ * (N : ℝ) := by
    have h := Nat.le_ceil ((p : ℝ) / δ)
    simpa only [mul_comm δ] using (div_le_iff₀ hδ).mp h
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hDen : R ^ p ≤ (A * σ) ^ N := by
    rw [← Real.rpow_natCast]
    calc
      R ^ (p : ℝ) ≤ R ^ (δ * (N : ℝ)) := Real.rpow_le_rpow_of_exponent_le hR hN
      _ = (R ^ δ) ^ N := Real.rpow_mul_natCast hR0.le _ _
      _ ≤ (A * σ) ^ N := pow_le_pow_left₀ (Real.rpow_nonneg hR0.le _) hg _
  have hScale : (2 * Real.pi / (ρ * (A * σ))) ^ N * I = C / (A * σ) ^ N := by
    dsimp [C]
    rw [← div_div, div_pow]
    ring
  apply (collar_tail_moment x e hA hσ hρ N v).trans
  change (2 * Real.pi / (ρ * (A * σ))) ^ N * I * ‖v‖ ≤ C / R ^ p * ‖v‖
  rw [hScale]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by dsimp [C]; positivity) (by positivity) hDen) (norm_nonneg _)

/-- Removing the offsets outside the collar gives an operator-norm
error of arbitrary inverse polynomial order, uniformly over the full
carrier. This is the estimate used before any later polar correction. -/
theorem window_fourier_collar {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (p : ℕ) :
    ∃ C ≥ 0, ∀ {R A σ : ℝ}, 1 ≤ R → 0 < A → 0 < σ → R ^ δ ≤ A * σ →
      ∀ (e : ℝ) (v : x.H.E),
        ‖windowOp x e σ v - ∫ z in (outsideCollar A σ ρ)ᶜ, windowIntegrand x e A σ v z‖ ≤
          (C / R ^ p) * ‖v‖ := by
  obtain ⟨C, hC, hTail⟩ := collar_tail_rapid x hδ hρ p
  refine ⟨C, hC, ?_⟩
  intro R A σ hR hA hσ hK e v
  rw [window_fourier x e hA hσ,
    ← integral_add_compl (outsideCollar_measurable A σ ρ) (windowIntegrand_integrable x e A σ v),
    add_sub_cancel_right]
  exact (norm_integral_le_integral_norm _).trans (hTail hR hA hσ hK e v)

end QG.Scalar.Binding.PressureFillingWindowFourier
