import QG.Scalar.Fields.Transfers.MovingWickCovariance
import QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval

/-! The free normal Hessian on the coordinate and momentum vacuum quadratures. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson
open private weighted_configuration_even
  from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

/-- The real amplitude bilinear form of the Hessian of the free energy
with multiplier the square of the tapered energy weight. -/
def signedFreeHessian (w : Space3 → ℝ) (f g : Amp) : ℝ :=
  2 * (pairAmp (weightAmp w f) (weightAmp w g)).re

private theorem weight_mul (w : Space3 → ℝ) (a : ℂ) (f : Amp) :
    weightAmp w (a • f) = a • weightAmp w f := by
  funext k i
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul]
  ring

private theorem weight_ae (w : Space3 → ℝ) {f g : Amp} (h : f =ᵐ[volume] g) :
    weightAmp w f =ᵐ[volume] weightAmp w g := by
  filter_upwards [h] with k hk
  simp only [weightAmp, hk]

private theorem shift_imaginary_configuration (u : realFrameSpace) :
    shift (Complex.I • configuration u) = (2 : ℝ) • u := by
  apply ext_inner_left ℝ
  intro v
  refine Eq.trans ?_ (real_inner_smul_right v u (2 : ℝ)).symm
  rw [shift_inner v (amplitude_smul _ (config_valid u)), pair_smul_right, config_pair]
  simp [Complex.mul_im]

theorem signedFree_configuration_killed (P : WickForm) (u : realFrameSpace) :
    P.quadraticVelocity (configuration u) =ᵐ[volume] 0 := by
  unfold WickForm.quadraticVelocity
  rw [shift_config]
  have h : (P.quadraticPart.translated 0).drift 1 = 0 := by
    have hL : (P.quadraticPart.translated 0).L = 0 := by
      simp [WickForm.quadraticPart, WickForm.translated]
    rw [WickForm.drift, hL]
    have hz : riesz (0 : WhiteLinear) = 0 := by
      apply ext_inner_left ℝ
      intro v
      calc
        _ = ⟪riesz (0 : WhiteLinear), v⟫_ℝ := real_inner_comm _ _
        _ = (0 : WhiteLinear) v := riesz_apply _ _
        _ = 0 := rfl
        _ = _ := (inner_zero_right v).symm
    rw [hz, smul_zero]

  rw [h]
  exact config_zero

/-- The exact white matrix of the installed quadratic velocity on the
momentum quadrature. The factor four is from translation and the Wick derivative. -/
theorem signedFree_velocity_matrix (P : WickForm) (u : realFrameSpace) :
    P.quadraticVelocity (Complex.I • configuration u) =ᵐ[volume]
      configuration ((-4 : ℝ) • riesz (P.B u)) := by
  unfold WickForm.quadraticVelocity
  rw [shift_imaginary_configuration]
  have hd : (P.quadraticPart.translated ((2 : ℝ) • u)).drift 1 =
      (-4 : ℝ) • riesz (P.B u) := by
    apply ext_inner_left ℝ
    intro v
    let L : WhiteLinear := (P.quadraticPart.translated ((2 : ℝ) • u)).L
    have hL (y : realFrameSpace) : L y = 4 * P.B u y := by
      change (0 + (2 : ℝ) • P.B ((2 : ℝ) • u) : WhiteLinear) y = _
      simp [map_smul, smul_apply, smul_eq_mul]
      ring
    have h₁ : ⟪v, riesz L⟫_ℝ = L v := (real_inner_comm _ _).trans (riesz_apply _ _)
    have h₂ : ⟪v, riesz (P.B u)⟫_ℝ = P.B u v :=
      (real_inner_comm _ _).trans (riesz_apply _ _)
    change ⟪v, (-(1 : ℝ)) • riesz L⟫_ℝ = _
    calc
      _ = (-(1 : ℝ)) * L v := (real_inner_smul_right v _ _).trans (by rw [h₁])
      _ = (-4 : ℝ) * P.B u v := by rw [hL]; ring
      _ = _ := ((real_inner_smul_right v _ (-4 : ℝ)).trans (by rw [h₂])).symm
  rw [← hd]

private theorem signedFreeHessian_mixed {w : Space3 → ℝ} (he : ∀ k, w (-k) = w k)
    (u v : realFrameSpace) (hu : Amplitude (weightAmp w (configuration u)))
    (hv : Amplitude (weightAmp w (configuration v))) :
    signedFreeHessian w (Complex.I • configuration u) (configuration v) = 0 ∧
      signedFreeHessian w (configuration v) (Complex.I • configuration u) = 0 := by
  obtain ⟨a, ha⟩ := weighted_configuration_even u he hu
  obtain ⟨d, hd⟩ := weighted_configuration_even v he hv
  unfold signedFreeHessian
  have hI : Complex.I • configuration a =ᵐ[volume]
      Complex.I • weightAmp w (configuration u) := by
    filter_upwards [ha] with k hk
    simp only [Pi.smul_apply, hk]
  rw [weight_mul, ← realFrame_pair_congr hI hd, ← realFrame_pair_congr hd hI]
  simp [pair_smul_left, pair_smul_right, config_pair, Complex.mul_re]

/-- Both diagonals in the differentiated covariance vanish on the paired
quadratures, before taking any sum. -/
theorem signedFree_singleShear_zero {w : Space3 → ℝ} (he : ∀ k, w (-k) = w k)
    (P : WickForm) (u : realFrameSpace)
    (hu : Amplitude (weightAmp w (configuration u)))
    (hv : Amplitude (weightAmp w (P.quadraticVelocity (Complex.I • configuration u)))) :
    let q := configuration u
    let p := Complex.I • q
    signedFreeHessian w q (P.quadraticVelocity q) = 0 ∧
    signedFreeHessian w (P.quadraticVelocity q) q = 0 ∧
    signedFreeHessian w p (P.quadraticVelocity p) = 0 ∧
    signedFreeHessian w (P.quadraticVelocity p) p = 0 := by
  let v := (P.quadraticPart.translated (shift (Complex.I • configuration u))).drift 1
  have hzero := weight_ae w (signedFree_configuration_killed P u)
  have hwzero : weightAmp w (0 : Amp) = 0 := by
    funext k i
    simp [weightAmp]
  rw [hwzero] at hzero
  dsimp only
  refine ⟨?_, ?_, (signedFreeHessian_mixed he u v hu hv).1,
    (signedFreeHessian_mixed he u v hu hv).2⟩
  · unfold signedFreeHessian
    rw [realFrame_pair_congr EventuallyEq.rfl hzero]
    simp [pairAmp]
  · unfold signedFreeHessian
    rw [realFrame_pair_congr hzero EventuallyEq.rfl]
    simp [pairAmp]

private theorem signedFree_riesz_parseval (b : WhiteBasis) (L : realFrameSpace →L[ℝ] ℝ) :
    HasSum (fun j => L (b j) ^ 2) (‖riesz L‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner (riesz L) (riesz L)
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun i => ?_
  have he : ⟪riesz L, b i⟫_ℝ = L (b i) := riesz_apply _ _
  calc
    L (b i) ^ 2 = L (b i) * L (b i) := pow_two _
    _ = ⟪riesz L, b i⟫_ℝ * ⟪b i, riesz L⟫_ℝ :=
      congrArg₂ (· * ·) he.symm ((real_inner_comm _ _).trans he).symm

/-- The real output-column norms are square-summable on every white basis.
The bound is independent of the basis and its finite truncation. -/
theorem signedFree_unweightedColumns (P : WickForm) (b : WhiteBasis) :
    let u (i : ℕ) := riesz (P.B (b i))
    Summable (fun i => ‖u i‖ ^ 2) ∧
      (∑' i, ‖u i‖ ^ 2) = ∑' ij : ℕ × ℕ, P.matrix b ij.1 ij.2 ^ 2 := by
  let a (ij : ℕ × ℕ) := P.matrix b ij.1 ij.2 ^ 2
  have h : Summable a := P.hs b
  have hRows (i : ℕ) := signedFree_riesz_parseval b (P.B (b i))
  have hs := ((summable_prod_of_nonneg (f := a) (fun _ => sq_nonneg _)).mp h).2
  have hEq (i : ℕ) : (∑' j, a (i, j)) = ‖riesz (P.B (b i))‖ ^ 2 := (hRows i).tsum_eq
  simp_rw [hEq] at hs
  refine ⟨hs, ?_⟩
  change (∑' i, ‖riesz (P.B (b i))‖ ^ 2) = ∑' ij, a ij
  rw [h.tsum_prod' (fun i => (hRows i).summable)]
  simp only [hEq]

/-- With real vacuum variance 1/4, the positive shear-squared contraction,
including the 1/2 in the signed correction, is one quarter the weighted
momentum-column square. -/
theorem signedFree_quadratic_column (w : Space3 → ℝ) (P : WickForm)
    (u : realFrameSpace)
    (hu : Amplitude (weightAmp w (P.quadraticVelocity (Complex.I • configuration u)))) :
    (1 / 2 : ℝ) * (1 / 4) *
      signedFreeHessian w (P.quadraticVelocity (Complex.I • configuration u))
        (P.quadraticVelocity (Complex.I • configuration u)) =
      (1 / 4 : ℝ) * normAmp
        (weightAmp w (P.quadraticVelocity (Complex.I • configuration u))) ^ 2 := by
  unfold signedFreeHessian
  rw [pair_norm_sq hu, ← Complex.ofReal_pow, Complex.ofReal_re]
  ring

private theorem signedFree_weight_multiplier {w : Space3 → ℝ} (hw : Measurable w)
    {M : ℝ} (hM : 0 ≤ M) (hW : ∀ k, |w k| ≤ M) (u : realFrameSpace) :
    Amplitude (weightAmp w (configuration u)) ∧
      normAmp (weightAmp w (configuration u)) ≤ M * ‖u‖ := by
  let f := configuration u
  let g := weightAmp w f
  let h := (M : ℂ) • f
  have hf : Amplitude f := config_valid u
  have hh : Amplitude h := amplitude_smul _ hf
  have hB (k : Space3) (i : Component) : ‖g k i‖ ≤ ‖h k i‖ := by
    change ‖(w k : ℂ) * f k i‖ ≤ ‖(M : ℂ) * f k i‖
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hW k) (norm_nonneg _)
  have hg : Amplitude g := by
    refine ⟨fun i => (hh.1 i).mono ?_ (ae_of_all _ fun k => hB k i), ?_⟩
    · exact hw.complex_ofReal.aestronglyMeasurable.mul (hf.1 i).aestronglyMeasurable
    · filter_upwards [hf.2] with k hk using screen_smul (w k : ℂ) hk
  refine ⟨hg, ?_⟩
  have hMono : normAmp g ≤ normAmp h := by
    unfold normAmp pairAmp
    rw [← RCLike.re_eq_complex_re,
      ← integral_re (amplitude_integrable hg hg), ← integral_re (amplitude_integrable hh hh)]
    apply Real.sqrt_le_sqrt
    apply integral_mono_ae (amplitude_integrable hg hg).re (amplitude_integrable hh hh).re
    refine ae_of_all _ fun k => ?_
    simp only [RCLike.re_eq_complex_re, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [mul_comm (starRingEnd ℂ _) _, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq] using pow_le_pow_left₀ (norm_nonneg _) (hB k i) 2
  refine hMono.trans_eq ?_
  rw [← ampLp_norm hh, ampLp_smul _ hf, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hM, ampLp_norm hf]
  rw [show f = configuration u from rfl, normAmp, config_pair, Complex.ofReal_re,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Summability and the band multiplier price at arbitrary signed strength.
The covariance and Hessian coefficients give the factor four in the bound. -/
theorem signedFree_quadraticTrace_le {w : Space3 → ℝ} (hw : Measurable w)
    {M : ℝ} (hM : 0 ≤ M) (hW : ∀ k, |w k| ≤ M)
    (P : WickForm) (b : WhiteBasis) (s : ℝ) :
    let col (i : ℕ) := weightAmp w
      ((s : ℂ) • P.quadraticVelocity (Complex.I • configuration (b i)))
    (∀ i, Amplitude (col i)) ∧
    Summable (fun i => (1 / 4 : ℝ) * normAmp (col i) ^ 2) ∧
    (∑' i, (1 / 4 : ℝ) * normAmp (col i) ^ 2) ≤
      4 * s^2 * M^2 * ∑' ij : ℕ × ℕ, P.matrix b ij.1 ij.2 ^ 2 := by
  let col (i : ℕ) := weightAmp w
    ((s : ℂ) • P.quadraticVelocity (Complex.I • configuration (b i)))
  let v (i : ℕ) := (-4 * s : ℝ) • riesz (P.B (b i))
  have hRep (i : ℕ) : col i =ᵐ[volume] weightAmp w (configuration (v i)) := by
    apply weight_ae
    have h := signedFree_velocity_matrix P (b i)
    have he := config_smul s ((-4 : ℝ) • riesz (P.B (b i)))
    rw [smul_smul, mul_comm s] at he
    filter_upwards [h, he] with k hk hke
    change (s : ℂ) • P.quadraticVelocity (Complex.I • configuration (b i)) k = _
    rw [hk]
    exact hke.symm
  have hValid (i : ℕ) : Amplitude (col i) := by
    have h := (signedFree_weight_multiplier hw hM hW (v i)).1
    refine ⟨fun j => (h.1 j).ae_eq ((hRep i).symm.mono fun k hk => congrFun hk j), ?_⟩
    filter_upwards [h.2, hRep i] with k hk hki
    exact hki ▸ hk
  have hBound (i : ℕ) : (1 / 4 : ℝ) * normAmp (col i)^2 ≤
      (4 * s^2 * M^2) * ‖riesz (P.B (b i))‖^2 := by
    obtain ⟨hValid', hLe⟩ := signedFree_weight_multiplier hw hM hW (v i)
    have hNorm : normAmp (col i) = normAmp (weightAmp w (configuration (v i))) := by
      rw [← ampLp_norm (hValid i), ← ampLp_norm hValid', ampLp_congr (hValid i) hValid' (hRep i)]
    rw [hNorm]
    calc
      _ ≤ 1 / 4 * (M * ‖v i‖)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hLe 2) (by positivity)
      _ = _ := by
        simp only [v, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
  obtain ⟨hSum, hEq⟩ := signedFree_unweightedColumns P b
  have hMajor := hSum.mul_left (4 * s^2 * M^2)
  have hCost := hMajor.of_nonneg_of_le (fun _ => by positivity) hBound
  refine ⟨hValid, hCost, (hCost.tsum_le_tsum hBound hMajor).trans_eq ?_⟩
  rw [tsum_mul_left, hEq]

/-- The strength parameter multiplies the actual velocity by a real scalar.
At every strength the single-shear coefficient is zero and the positive
contraction is quadratic in strength. -/
theorem signedFree_strength_derivative (price : ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 2 * price) (2 * s * price) s := by
  simpa only [id_eq, Pi.pow_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one, mul_one,
    mul_comm price] using ((hasDerivAt_id s).pow 2).mul_const price


/-- Derivative of the actual convergent trace series in the shear strength.
The real direction varies the multiplier of the centered Wick velocity. -/
theorem signedFree_quadraticTrace_strength {w : Space3 → ℝ} (hw : Measurable w)
    {M : ℝ} (hM : 0 ≤ M) (hW : ∀ k, |w k| ≤ M)
    (P : WickForm) (b : WhiteBasis) (s : ℝ) :
    let col (t : ℝ) (i : ℕ) := weightAmp w
      ((t : ℂ) • P.quadraticVelocity (Complex.I • configuration (b i)))
    let trace (t : ℝ) := ∑' i, (1/4 : ℝ) * normAmp (col t i)^2
    HasDerivAt trace (2*s*trace 1) s := by
  let col (t : ℝ) (i : ℕ) := weightAmp w
    ((t : ℂ) • P.quadraticVelocity (Complex.I • configuration (b i)))
  let trace (t : ℝ) := ∑' i, (1/4 : ℝ) * normAmp (col t i)^2
  have hCol (i : ℕ) : Amplitude (col 1 i) :=
    (signedFree_quadraticTrace_le hw hM hW P b 1).1 i
  have hTerm (t : ℝ) (i : ℕ) :
      (1/4 : ℝ) * normAmp (col t i)^2 = t^2 * ((1/4 : ℝ) * normAmp (col 1 i)^2) := by
    have he : col t i = (t : ℂ) • col 1 i := by
      simp only [col, Complex.ofReal_one, one_smul, weight_mul]
    rw [he, ← ampLp_norm (amplitude_smul _ (hCol i)), ampLp_smul _ (hCol i),
      norm_smul, Complex.norm_real, Real.norm_eq_abs, ampLp_norm (hCol i),
      mul_pow, sq_abs]
    ring
  have he : trace = fun t => t^2 * trace 1 := by
    funext t
    calc
      trace t = ∑' i, (1/4 : ℝ) * normAmp (col t i)^2 := rfl
      _ = ∑' i, t^2 * ((1/4 : ℝ) * normAmp (col 1 i)^2) := tsum_congr (hTerm t)
      _ = t^2 * trace 1 := tsum_mul_left
  change HasDerivAt trace (2*s*trace 1) s
  convert signedFree_strength_derivative (trace 1) s using 1

end QG.Scalar.Fields
