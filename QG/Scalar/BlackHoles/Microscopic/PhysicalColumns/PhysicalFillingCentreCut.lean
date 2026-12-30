import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWindowFourier

/-! The smooth mask in the actual total body momentum. Its Fourier
representation consists solely of common spatial translations. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Microscopic.PhysicalFillingCentreCut

set_option maxHeartbeats 4000000

open QG.Scalar.Binding.PressureFillingSmoothCut (energyMomentumMask energyMomentumMask_smooth
  energyMomentumMask_mem energyMomentumMask_support)
open QG.Scalar.Binding.PressureFillingFinalWindow (bodySpatial bodySpatial_shell)
open QG.Scalar.Binding.PressureFillingNeutralSpectral (momentumFrequency translation)
open QG.Scalar.Binding.PressureFillingOrbitIntegral (orbitIntegrand orbitIntegrand_integrable
  bounded_eq_orbit_integral)
open private wave_bounded from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight

/-- The radial part of the adopted filling cutoff, at unit scale. -/
def unitMask (q : Space3) : ℂ := (energyMomentumMask 0 1 (0, q) : ℂ)

theorem unitMask_smooth : ContDiff ℝ ∞ unitMask :=
  Complex.ofRealCLM.contDiff.comp ((energyMomentumMask_smooth 0 1).comp (by fun_prop))

theorem norm_unitMask_le (q : Space3) : ‖unitMask q‖ ≤ 1 := by
  have h := energyMomentumMask_mem 0 1 (0, q)
  rw [unitMask, Complex.norm_real, Real.norm_of_nonneg h.1]
  exact h.2

theorem unitMask_support : Function.support unitMask ⊆ Metric.ball 0 1 := by
  intro q hq
  have h : (0, q) ∈ Function.support (energyMomentumMask 0 1) := by
    intro hz
    exact hq (by simp [unitMask, hz])
  have hs := energyMomentumMask_support zero_lt_one h
  simpa only [Metric.mem_ball, dist_zero_right] using hs.2

private def profile : 𝓢(Space3, ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) 1)
    (unitMask_support.trans Metric.ball_subset_closedBall)).toSchwartzMap unitMask_smooth

def kernel : 𝓢(Space3, ℂ) := 𝓕 profile

/-- On the common momentum, the scaled symbol is independent of energy. -/
def symbol (c : Constants) (σ : ℝ) (q : Four) : ℂ :=
  unitMask (σ⁻¹ • bodySpatial c q)

theorem symbol_bb (c : Constants) (σ : ℝ) : IsBoundedBorel (symbol c σ) := by
  refine ⟨unitMask_smooth.continuous.measurable.comp ?_, 1, fun _ => norm_unitMask_le _⟩
  unfold bodySpatial momentumFrequency
  fun_prop

variable {c : Constants} (x : Realized c)

def cut (σ : ℝ) : Op x.H := x.F.charge.bounded (symbol c σ)

theorem cut_wave (σ : ℝ) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (cut x σ v) k =
      unitMask (σ⁻¹ • BH.Body.momentum c k) • x.F.wave n v k := by
  simpa only [cut, symbol, bodySpatial_shell] using wave_bounded x (symbol_bb c σ) n v

/-- The smooth total-momentum mask preserves every original spectral
support condition and adds its strict combined momentum radius. -/
theorem cut_supported {σ : ℝ} (hσ : 0 < σ) {v : x.H.E}
    {A : ∀ n, Shell n → Spins n → Prop} (h : QG.Canonical.BodyPlacement.Supported x v A) :
    QG.Canonical.BodyPlacement.Supported x (cut x σ v)
      (fun n k s => A n k s ∧ ‖BH.Body.momentum c k‖ < σ) := by
  intro n
  filter_upwards [h n, cut_wave x σ n v] with k hk hc s hs
  have he : x.F.wave n (cut x σ v) k s =
      unitMask (σ⁻¹ • BH.Body.momentum c k) * x.F.wave n v k s := congrFun hc s
  rw [he] at hs
  refine ⟨hk s (right_ne_zero_of_mul hs), ?_⟩
  have hmem := unitMask_support (left_ne_zero_of_mul hs)
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),
    ← div_eq_inv_mul] at hmem
  exact (div_lt_iff₀ hσ).mp hmem |>.trans_eq (one_mul σ)

private def offset (σ : ℝ) (z : Space3) : Space3 := (2 * Real.pi / σ) • z

private def address (σ : ℝ) (z : Space3) : Four := (0, (-c.length) • offset σ z)

private theorem phase_eq {σ : ℝ} (hσ : 0 < σ) (z : Space3) (q : Four) :
    Complex.exp ((2 * Real.pi * ⟪z, σ⁻¹ • bodySpatial c q⟫_ℝ : ℝ) * Complex.I) =
      character c.hbar (address (c := c) σ z) q := by
  have hs : bodySpatial c q = (c.length / c.hbar) • q.2 := by
    rw [bodySpatial, momentumFrequency, smul_smul, mul_div_cancel₀ _ (by positivity)]
  have he : 2 * Real.pi * ⟪z, σ⁻¹ • bodySpatial c q⟫_ℝ =
      ((address (c := c) σ z).1 * q.1 - ⟪(address (c := c) σ z).2, q.2⟫_ℝ) / c.hbar := by
    rw [hs]
    simp only [address, offset, zero_mul, zero_sub, real_inner_smul_left, real_inner_smul_right]
    field_simp [hσ.ne']
  rw [he, character, mul_comm]

private theorem symbol_fourier {σ : ℝ} (hσ : 0 < σ) (q : Four) :
    symbol c σ q = ∫ z, kernel z * character c.hbar (address (c := c) σ z) q := by
  change profile (σ⁻¹ • bodySpatial c q) = _
  have hi : 𝓕⁻ kernel = profile := FourierTransform.fourierInv_fourier_eq profile
  rw [← hi, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    rw [smul_eq_mul, phase_eq hσ, mul_comm]

private theorem address_continuous (σ : ℝ) : Continuous (address (c := c) σ) := by
  unfold address offset
  fun_prop

private theorem integrand_eq (σ : ℝ) (v : x.H.E) (z : Space3) :
    orbitIntegrand x (address (c := c) σ) kernel v z =
      kernel z • translation x (offset σ z) v := rfl

theorem cut_fourier {σ : ℝ} (hσ : 0 < σ) (v : x.H.E) :
    cut x σ v = ∫ z, kernel z • translation x ((2 * Real.pi / σ) • z) v := by
  exact (bounded_eq_orbit_integral x (address_continuous (c := c) σ) kernel.continuous
    kernel.integrable (symbol_bb c σ) (symbol_fourier hσ) v).trans
    (integral_congr_ae (ae_of_all _ (integrand_eq x σ v)))

/-- Spatial leakage after the total momentum mask. The tail term is
uniform over the full input carrier and every test of bounded norm. -/
theorem cut_read {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A σ ρ : ℝ} (hA : 0 < A) (hσ : 0 < σ) (hρ : 0 < ρ) (N : ℕ)
    (T : x.H.E →L[ℂ] E) (v : x.H.E) {ε : ℝ} (hε : 0 ≤ ε)
    (hLocal : ∀ y : Space3, ‖y‖ < ρ → ‖T (translation x (A • y) v)‖ ≤ ε * ‖v‖) :
    ‖T (cut x σ v)‖ ≤
      ((∫ z, ‖kernel z‖) * ε + ‖T‖ * (2 * Real.pi / (ρ * (A * σ))) ^ N *
        (∫ z, ‖z‖ ^ N * ‖kernel z‖)) * ‖v‖ := by
  let g : Space3 → x.H.E := orbitIntegrand x (address (c := c) σ) kernel v
  let w := 2 * Real.pi / (ρ * (A * σ))
  let D (z : Space3) := (‖kernel z‖ * ε + (‖T‖ * w^N) * (‖z‖^N * ‖kernel z‖)) * ‖v‖
  have hw : 0 < w := by dsimp [w]; positivity
  have hg : Integrable g :=
    orbitIntegrand_integrable x (address_continuous (c := c) σ) kernel.continuous kernel.integrable v
  have hCut : cut x σ v = ∫ z, g z :=
    bounded_eq_orbit_integral x (address_continuous (c := c) σ) kernel.continuous kernel.integrable
      (symbol_bb c σ) (symbol_fourier hσ) v
  have hMoment : Integrable (fun z : Space3 => ‖z‖ ^ N * ‖kernel z‖) :=
    kernel.integrable_pow_mul volume N
  have hI : Integrable D :=
    ((kernel.integrable.norm.mul_const ε).add (hMoment.const_mul (‖T‖ * w^N))).mul_const ‖v‖
  have hDom (z : Space3) : ‖T (g z)‖ ≤ D z := by
    have hg' : g z = kernel z • translation x (offset σ z) v := integrand_eq x σ v z
    by_cases hz : ‖offset σ z‖ < A*ρ
    · have hy : ‖A⁻¹ • offset σ z‖ < ρ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA.le), ← div_eq_inv_mul,
          div_lt_iff₀ hA, mul_comm ρ A]
        exact hz
      have hScale : A • (A⁻¹ • offset σ z) = offset σ z := by
        rw [smul_smul, mul_inv_cancel₀ hA.ne', one_smul]
      have hL := hLocal _ hy
      rw [hScale] at hL
      rw [hg', map_smul, norm_smul]
      have hWeighted := mul_le_mul_of_nonneg_left hL (norm_nonneg (kernel z))
      rw [← mul_assoc] at hWeighted
      exact hWeighted.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
    · have hZ : A * ρ ≤ ‖offset σ z‖ := not_lt.mp hz
      rw [offset, norm_smul, Real.norm_of_nonneg (by positivity)] at hZ
      have he : w * ‖z‖ = ((2 * Real.pi / σ) * ‖z‖) / (A * ρ) := by
        dsimp [w]
        field_simp
      have hp : 1 ≤ w * ‖z‖ := by
        rw [he, le_div_iff₀ (mul_pos hA hρ), one_mul]
        exact hZ
      have hpN := pow_le_pow_left₀ zero_le_one hp N
      rw [one_pow, mul_pow] at hpN
      calc
        _ ≤ ‖T‖ * ‖g z‖ := T.le_opNorm _
        _ = (‖T‖ * ‖kernel z‖) * ‖v‖ := by
          rw [hg', norm_smul, LinearIsometryEquiv.norm_map, mul_assoc]
        _ ≤ (‖T‖ * ‖kernel z‖) * (w^N * ‖z‖^N) * ‖v‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hpN (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ D z := by
          dsimp [D]
          have hE : 0 ≤ ‖kernel z‖ * ε := mul_nonneg (norm_nonneg _) hε
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          linarith only [hE, show ‖T‖ * ‖kernel z‖ * (w^N * ‖z‖^N) =
            ‖T‖ * w^N * (‖z‖^N * ‖kernel z‖) by ring]
  rw [hCut, ← T.integral_comp_comm hg]
  refine (norm_integral_le_of_norm_le hI (ae_of_all _ hDom)).trans_eq ?_
  simp only [D, integral_mul_const]
  rw [integral_add (kernel.integrable.norm.mul_const ε) (hMoment.const_mul _),
    integral_mul_const, integral_const_mul]

end QG.Scalar.Microscopic.PhysicalFillingCentreCut
