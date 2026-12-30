import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialPacketTail

/-! The distance-tail estimate on an actual radial leg with every other
variable in its original Hilbert norm. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace
open QG.ScalarModel

namespace QG.Scalar.Evaporation.TerminalSpectatorTail

open TerminalRadialPacketTail
open private iteratedDeriv_integrable from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialPacketTail

variable {H : Hilbert}

/-- The positive-sign radial Fourier integral, keeping the full coefficient
in the Hilbert space of the other legs. -/
def transform (f : ℝ → H.E) (x : ℝ) : H.E :=
  (Real.sqrt (2 * Real.pi))⁻¹ • (∫ p, cis (x * p) • f p)

private theorem transform_eq_fourier (f : ℝ → H.E) (x : ℝ) :
    transform f x = (Real.sqrt (2 * Real.pi))⁻¹ • (𝓕 f) (-x / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, transform]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  have harg : -2 * Real.pi * p * (-x / (2 * Real.pi)) = x * p := by
    field_simp [Real.pi_ne_zero]
  congr 1
  unfold cis
  rw [← harg]
  congr 1
  push_cast
  ring

theorem transform_continuous {f : ℝ → H.E} (hf : Integrable f) : Continuous (transform f) := by
  have hFourier : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  change Continuous (fun x => transform f x)
  simp_rw [transform_eq_fourier]
  exact continuous_const.smul (hFourier.comp (by fun_prop))

theorem transform_modulated (f : ℝ → H.E) (c x : ℝ) :
    transform (fun p => cis (-c * p) • f p) x = transform f (x - c) := by
  unfold transform
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  rw [smul_smul]
  congr 1
  unfold cis
  rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  congr 3
  ring

/-- Integrating one radial leg by parts costs its derivative in the
Hilbert norm, uniformly over every spectator coordinate. -/
theorem transform_weight_norm_le {f : ℝ → H.E} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (n : ℕ) (x : ℝ) :
    |x| ^ n * ‖transform f x‖ ≤ derivativeL1 f n / Real.sqrt (2 * Real.pi) := by
  have hτ : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have cast_scale : (2 * (Real.pi : ℂ)) * ((-x / (2 * Real.pi) : ℝ) : ℂ) = (-x : ℝ) := by
    exact_mod_cast (show (2 * Real.pi) * (-x / (2 * Real.pi)) = -x by field_simp [hτ])
  have hparts : transform (iteratedDeriv n f) x = ((-x : ℝ) * Complex.I) ^ n • transform f x := by
    simp only [transform_eq_fourier, Real.fourier_iteratedDeriv
      (show ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) f from hf)
      (fun m _ => iteratedDeriv_integrable hf hc m) (by simp : (n : ℕ∞) ≤ ⊤)]
    rw [mul_comm _ Complex.I, mul_assoc Complex.I, cast_scale, mul_comm Complex.I, smul_comm]
  have hnorm (g : ℝ → H.E) : ‖transform g x‖ ≤ (∫ p, ‖g p‖) / Real.sqrt (2 * Real.pi) := by
    rw [transform, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_) (by positivity)
    apply integral_congr_ae
    filter_upwards with p
    rw [norm_smul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]
  have h := hnorm (iteratedDeriv n f)
  rwa [hparts, norm_smul, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_neg] at h

private theorem iteratedDeriv_tsupport_subset (f : ℝ → H.E) (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    exact (ih (deriv f)).trans tsupport_deriv_subset

/-- The packet's derivative norm in the original radial and spectator
variables pays only the square root of the common frequency width. -/
theorem derivativeL1_le_sqrt_band {f : ℝ → H.E} (hf : ContDiff ℝ ∞ f) {lo hi : ℝ}
    (hlo : lo ≤ hi) (hband : tsupport f ⊆ Icc lo hi) (n : ℕ) :
    derivativeL1 f n ≤ Real.sqrt (hi - lo) * Real.sqrt (∫ p, ‖iteratedDeriv n f p‖ ^ 2) := by
  let w := fun p => ‖iteratedDeriv n f p‖
  let μ := (volume : Measure ℝ).restrict (Icc lo hi)
  have hs : tsupport (iteratedDeriv n f) ⊆ Icc lo hi := (iteratedDeriv_tsupport_subset f n).trans hband
  have hzero (p : ℝ) (hp : p ∉ Icc lo hi) : w p = 0 := by
    dsimp only [w]
    rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hs h)), norm_zero]
  have hw : Continuous w := (hf.continuous_iteratedDeriv n (by simp)).norm
  have hws : HasCompactSupport w := by
    apply (isCompact_Icc : IsCompact (Icc lo hi)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro p hp
    by_contra h
    exact hp (hzero p h)
  let : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hHolder : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hHolder
    (f := fun _ => 1) (g := w) (Eventually.of_forall fun _ => zero_le_one)
    (Eventually.of_forall fun _ => norm_nonneg _) (memLp_const _) (hw.memLp_of_hasCompactSupport hws)
  simp only [one_mul, Real.rpow_two, one_pow, integral_const, smul_eq_mul, mul_one,
    ← Real.sqrt_eq_rpow] at h
  have hVol : μ.real univ = hi - lo := by
    simpa [μ, measureReal_def] using Real.volume_real_Icc_of_le hlo
  rw [hVol] at h
  change (∫ p in Icc lo hi, w p) ≤ Real.sqrt (hi - lo) * Real.sqrt (∫ p in Icc lo hi, w p ^ 2) at h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by rw [hzero p hp]; norm_num)] at h
  exact h

/-- The original squared Lebesgue distance tail for an entangled outgoing
packet. Every fixed derivative rate strictly below the flight-margin
exponent is allowed, including the high-band rates of Volume V. -/
theorem detector_spectatorTail_rapid {ι : Type*} (f : ℝ → ι → ℝ → H.E) (center : ℝ → ι → ℝ)
    (C K a : ℝ) (ha : a < 5 / 2)
    (hsmooth : ∀ R, 1 ≤ R → ∀ i, ContDiff ℝ ∞ (f R i) ∧ HasCompactSupport (f R i))
    (hcenter : ∀ R, 1 ≤ R → ∀ i, R ^ (5 / 2 : ℝ) ≤ center R i ∧ center R i ≤ C * R ^ 3)
    (hbudget : ∀ n : ℕ, 0 < n → ∃ B ≥ 0, ∀ R, 1 ≤ R → ∀ i,
      derivativeL1 (f R i) n ≤ B * R ^ (K + a * (n : ℝ))) (L : ℝ) :
    ∃ A ≥ 0, ∀ R, 1 ≤ R → ∀ i,
      IntegrableOn (fun x => ‖transform (fun p => cis (-(center R i) * p) • f R i p) x‖ ^ 2)
        (detectorInterval C R)ᶜ ∧
      (∫ x in (detectorInterval C R)ᶜ,
        ‖transform (fun p => cis (-(center R i) * p) • f R i p) x‖ ^ 2) ≤ A * R ^ (-L) := by
  simpa only [transform_modulated] using detector_shifted_tail_sq_rapid
    (fun R i x => ‖transform (f R i) x‖) (fun R i n => derivativeL1 (f R i) n) center C K a ha
    (fun R hR i => (transform_continuous
      ((hsmooth R hR i).1.continuous.integrable_of_hasCompactSupport (hsmooth R hR i).2)).norm)
    (fun _ _ _ _ => norm_nonneg _) (fun _ _ _ _ => derivativeL1_nonneg _ _)
    (fun R hR i => transform_weight_norm_le (hsmooth R hR i).1 (hsmooth R hR i).2)
    hcenter hbudget L

/-- The broad higher bands can use derivative budgets in the physical
radial-and-spectator `L²` norm. A polynomial bandwidth changes only the
fixed prefactor exponent. -/
theorem detector_spectatorTail_rapid_of_band {ι : Type*} (f : ℝ → ι → ℝ → H.E)
    (center lo hi : ℝ → ι → ℝ) (C K a b W : ℝ) (ha : a < 5 / 2)
    (hsmooth : ∀ R, 1 ≤ R → ∀ i, ContDiff ℝ ∞ (f R i))
    (hband : ∀ R, 1 ≤ R → ∀ i, lo R i ≤ hi R i ∧
      tsupport (f R i) ⊆ Icc (lo R i) (hi R i) ∧ hi R i - lo R i ≤ W * R ^ (2 * b))
    (hcenter : ∀ R, 1 ≤ R → ∀ i, R ^ (5 / 2 : ℝ) ≤ center R i ∧ center R i ≤ C * R ^ 3)
    (hbudget : ∀ n : ℕ, 0 < n → ∃ B ≥ 0, ∀ R, 1 ≤ R → ∀ i,
      Real.sqrt (∫ p, ‖iteratedDeriv n (f R i) p‖ ^ 2) ≤ B * R ^ (K + a * (n : ℝ)))
    (L : ℝ) : ∃ A ≥ 0, ∀ R, 1 ≤ R → ∀ i,
      IntegrableOn (fun x => ‖transform (fun p => cis (-(center R i) * p) • f R i p) x‖ ^ 2)
        (detectorInterval C R)ᶜ ∧
      (∫ x in (detectorInterval C R)ᶜ,
        ‖transform (fun p => cis (-(center R i) * p) • f R i p) x‖ ^ 2) ≤ A * R ^ (-L) := by
  apply detector_spectatorTail_rapid f center C (b + K) a ha _ hcenter _ L
  · intro R hR i
    exact ⟨hsmooth R hR i, isCompact_Icc.of_isClosed_subset isClosed_closure (hband R hR i).2.1⟩
  intro n hn
  obtain ⟨B, hB, hNorm⟩ := hbudget n hn
  refine ⟨Real.sqrt W * B, mul_nonneg (Real.sqrt_nonneg _) hB, fun R hR i => ?_⟩
  obtain ⟨hlo, hs, hwidth⟩ := hband R hR i
  have hR₀ := zero_lt_one.trans_le hR
  have hroot : Real.sqrt (hi R i - lo R i) ≤ Real.sqrt W * R ^ b := by
    refine (Real.sqrt_le_sqrt hwidth).trans_eq ?_
    rw [Real.sqrt_mul' W (Real.rpow_nonneg hR₀.le _), Real.sqrt_eq_rpow (R ^ (2 * b)),
      ← Real.rpow_mul hR₀.le, show 2 * b * (1 / 2 : ℝ) = b by ring]
  calc
    _ ≤ Real.sqrt (hi R i - lo R i) * Real.sqrt (∫ p, ‖iteratedDeriv n (f R i) p‖ ^ 2) :=
      derivativeL1_le_sqrt_band (hsmooth R hR i) hlo hs n
    _ ≤ (Real.sqrt W * R ^ b) * (B * R ^ (K + a * (n : ℝ))) :=
      mul_le_mul hroot (hNorm R hR i) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      rw [show (Real.sqrt W * R ^ b) * (B * R ^ (K + a * (n : ℝ))) =
        (Real.sqrt W * B) * (R ^ b * R ^ (K + a * (n : ℝ))) by ring,
        ← Real.rpow_add hR₀, add_assoc]

end QG.Scalar.Evaporation.TerminalSpectatorTail
