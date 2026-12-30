import QG.Boson.Labels.Weights
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalShellCut
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Fourier half-order bounds for the real spatial errors of `sp:V:det`. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff LineDeriv SchwartzMap
open QG.ScalarModel (Axis Space3 Test axis)
open QG.Boson.Labels

namespace QG.Scalar.Evaporation.TerminalShellAmplitude

open TerminalRadialPacketTail (detectorInterval)
open TerminalShellCut (cutWave omittedWave shellCut)

/-- The squared momentum half-weight is integrable on the physical unit ball. -/
theorem inverseNorm_integrableOn_ball :
    IntegrableOn (fun k : Space3 => ‖k‖⁻¹) (ball 0 1) := by
  exact integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by norm_num)
    (Eventually.of_forall fun k => by simp [Real.rpow_neg_one]) (by fun_prop)

/-- The actual three-dimensional low-frequency integral is `2π`. -/
theorem inverseNorm_integral_ball : (∫ k : Space3 in ball 0 1, ‖k‖⁻¹) = 2 * Real.pi := by
  let f : ℝ → ℝ := (Iio (1 : ℝ)).indicator Inv.inv
  have hball : (fun k : Space3 => f ‖k‖) = (ball (0 : Space3) 1).indicator (fun k => ‖k‖⁻¹) := by
    funext k
    by_cases hk : ‖k‖ < 1 <;> simp [f, mem_ball, dist_zero_right, hk]
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  have hrad (r : ℝ) : r ^ (Module.finrank ℝ Space3 - 1) • f r =
      (Iio (1 : ℝ)).indicator id r := by
    by_cases hr : r < 1
    · by_cases hz : r = 0
      · subst r
        norm_num [f, hdim]
      · simp only [f, hdim, Nat.reduceSubDiff, indicator_of_mem (mem_Iio.mpr hr), smul_eq_mul, id_eq]
        rw [pow_two, mul_assoc, mul_inv_cancel₀ hz, mul_one]
    · simp [f, show r ∉ Iio (1 : ℝ) from hr]
  have hvolume : (Module.finrank ℝ Space3 : ℝ) * volume.real (ball (0 : Space3) 1) =
      4 * Real.pi := by
    rw [hdim, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one]
    push_cast
    ring
  have hinter : Ioi (0 : ℝ) ∩ Iio 1 = Ioo 0 1 := rfl
  rw [← integral_indicator measurableSet_ball, ← hball, integral_fun_norm_addHaar volume]
  simp_rw [hrad]
  rw [setIntegral_indicator measurableSet_Iio, hinter, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    hvolume, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  change 4 * Real.pi * (∫ r in (0 : ℝ)..1, r) = _
  rw [integral_id]
  ring

/-- The Fourier normalization times the spatial `L¹` norm bounds every physical frequency,
including those introduced by the smooth cutoff. -/
theorem transformSchwartz_norm_le_l1 (f : Test) (k : Space3) :
    ‖transformSchwartz f k‖ ≤ (2 * Real.pi) ^ (-3 / 2 : ℝ) * ∫ x, ‖f x‖ := by
  rw [transformSchwartz_apply]
  unfold QG.ScalarModel.transform
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [Complex.norm_exp]

private theorem sq_integrable {𝕜 : Type*} [RCLike 𝕜] (f : 𝓢(Space3, 𝕜)) :
    Integrable (fun x => ‖f x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp (f.memLp 2)

/-- Real squared-norm Plancherel in the physical Fourier normalization. -/
theorem transformSchwartz_integral_sq (f : Test) :
    (∫ k, ‖transformSchwartz f k‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  have h := transformSchwartz_parseval f f
  have hF (k : Space3) : conj (transformSchwartz f k) * transformSchwartz f k =
      ((‖transformSchwartz f k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  simp_rw [hF, integral_complex_ofReal] at h
  simp only [Real.norm_eq_abs, sq_abs]
  simpa only [pow_two] using Complex.ofReal_injective h

private theorem axis_sq_fourier (f : Test) (k : Space3) :
    ‖k‖ ^ 2 * ‖transformSchwartz f k‖ ^ 2 =
      ∑ i : Axis, ‖transformSchwartz (∂_{axis i} f) k‖ ^ 2 := by
  simp_rw [transformSchwartz_lineDeriv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    mul_pow, ← Finset.sum_mul, EuclideanSpace.norm_sq_eq]

/-- The first spatial derivatives control the full squared Fourier weight;
the identity uses the three actual physical coordinate axes. -/
theorem transformSchwartz_integral_frequency_sq (f : Test) :
    (∫ k, ‖k‖ ^ 2 * ‖transformSchwartz f k‖ ^ 2) =
      ∑ i : Axis, ∫ x, ‖(∂_{axis i} f) x‖ ^ 2 := by
  simp_rw [axis_sq_fourier f]
  rw [integral_finsetSum _ (fun i _ => sq_integrable _)]
  simp_rw [transformSchwartz_integral_sq]

/-- Both real half-weight squares in the exact `Lp` model of the labels. -/
theorem positionToLp_norm_sq (g : 𝓢(Space3, ℂ)) :
    ‖positionToLp g‖ ^ 2 = ∫ k, ‖k‖ * ‖g k‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [positionToLp_coe g] with k hk
  rw [hk, inner_self_eq_norm_sq_to_K]
  change ((‖(positionWeight k : ℂ) * g k‖ : ℂ) ^ 2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, positionWeight, Real.sq_sqrt (norm_nonneg _)]

theorem momentumToLp_norm_sq (g : 𝓢(Space3, ℂ)) :
    ‖momentumToLp g‖ ^ 2 = ∫ k, ‖k‖⁻¹ * ‖g k‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [momentumToLp_coe g] with k hk
  rw [hk, inner_self_eq_norm_sq_to_K]
  change ((‖(momentumWeight k : ℂ) * g k‖ : ℂ) ^ 2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, momentumWeight, inv_pow, positionWeight, Real.sq_sqrt (norm_nonneg _)]

private theorem weighted_sq_integrable (b : MomentumLp) {g : Space3 → ℝ}
    (hg : (fun k => ‖b k‖ ^ 2) =ᵐ[volume] g) : Integrable g :=
  ((memLp_two_iff_integrable_sq_norm (Lp.memLp b).aestronglyMeasurable).mp (Lp.memLp b)).congr hg

private theorem positionMass_integrable (g : 𝓢(Space3, ℂ)) :
    Integrable (fun k => ‖k‖ * ‖g k‖ ^ 2) := by
  apply weighted_sq_integrable (positionToLp g)
  filter_upwards [positionToLp_coe g] with k hk
  rw [hk, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, positionWeight,
    Real.sq_sqrt (norm_nonneg _)]

private theorem momentumMass_integrable (g : 𝓢(Space3, ℂ)) :
    Integrable (fun k => ‖k‖⁻¹ * ‖g k‖ ^ 2) := by
  apply weighted_sq_integrable (momentumToLp g)
  filter_upwards [momentumToLp_coe g] with k hk
  rw [hk, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, momentumWeight, inv_pow,
    positionWeight, Real.sq_sqrt (norm_nonneg _)]

/-- The positive momentum half-weight on the high-frequency part is bounded
in square by the ordinary first-derivative Fourier weight. -/
theorem positionWeight_sq_le_high {k : Space3} (hk : 1 ≤ ‖k‖) :
    positionWeight k ^ 2 ≤ ‖k‖ ^ 2 := by
  rw [positionWeight, Real.sq_sqrt (norm_nonneg _)]
  nlinarith [mul_nonneg (norm_nonneg k) (sub_nonneg.mpr hk)]

/-- On the complement of the low-frequency ball the negative weight in
square is bounded by the ordinary Plancherel weight. -/
theorem momentumWeight_sq_le_high {k : Space3} (hk : 1 ≤ ‖k‖) :
    momentumWeight k ^ 2 ≤ 1 := by
  rw [momentumWeight, inv_pow, positionWeight, Real.sq_sqrt (norm_nonneg _)]
  exact inv_le_one_of_one_le₀ hk

/-- The positive half-order spatial error is controlled by the mass and
the three first spatial derivatives, with the physical normalization. -/
theorem positionToLp_sq_le_spatial (f : Test) :
    ‖positionToLp (transformSchwartz f)‖ ^ 2 ≤
      (∫ x, ‖f x‖ ^ 2) + ∑ i : Axis, ∫ x, ‖(∂_{axis i} f) x‖ ^ 2 := by
  let g := transformSchwartz f
  have h₀ : Integrable (fun k => ‖g k‖ ^ 2) := sq_integrable g
  have h₂ : Integrable (fun k => ‖k‖ ^ 2 * ‖g k‖ ^ 2) := by
    simp_rw [show ∀ k, ‖k‖ ^ 2 * ‖g k‖ ^ 2 = _ from axis_sq_fourier f]
    exact integrable_finsetSum _ fun i _ => sq_integrable _
  have hbound (k : Space3) : ‖k‖ * ‖g k‖ ^ 2 ≤ ‖g k‖ ^ 2 + ‖k‖ ^ 2 * ‖g k‖ ^ 2 := by
    rw [← one_add_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [sq_nonneg (‖k‖ - 1)]
  rw [positionToLp_norm_sq, ← transformSchwartz_integral_sq f,
    ← transformSchwartz_integral_frequency_sq f, ← integral_add h₀ h₂]
  exact integral_mono (positionMass_integrable g) (h₀.add h₂) hbound

/-- The low-frequency contribution to the negative half-order norm is
bounded by `2π` times the squared uniform Fourier bound. -/
theorem momentumLow_sq_le_l1 (f : Test) :
    (∫ k : Space3 in ball 0 1, ‖k‖⁻¹ * ‖transformSchwartz f k‖ ^ 2) ≤
      2 * Real.pi * ((2 * Real.pi) ^ (-3 / 2 : ℝ) * ∫ x, ‖f x‖) ^ 2 := by
  let B := (2 * Real.pi) ^ (-3 / 2 : ℝ) * ∫ x, ‖f x‖
  have hmajor : IntegrableOn (fun k : Space3 => B ^ 2 * ‖k‖⁻¹) (ball 0 1) :=
    inverseNorm_integrableOn_ball.const_mul (B ^ 2)
  refine (setIntegral_mono_on (momentumMass_integrable (transformSchwartz f)).integrableOn
    hmajor measurableSet_ball (fun k _ => ?_)).trans_eq ?_
  · rw [mul_comm (B ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (transformSchwartz_norm_le_l1 f k) 2) (inv_nonneg.mpr (norm_nonneg k))
  · rw [integral_const_mul, inverseNorm_integral_ball, mul_comm]

/-- The negative half-order spatial error is controlled by `L¹` at low
frequency and by the ordinary mass at high frequency. -/
theorem momentumToLp_sq_le_spatial (f : Test) :
    ‖momentumToLp (transformSchwartz f)‖ ^ 2 ≤
      2 * Real.pi * ((2 * Real.pi) ^ (-3 / 2 : ℝ) * ∫ x, ‖f x‖) ^ 2 + ∫ x, ‖f x‖ ^ 2 := by
  let g := transformSchwartz f
  let S : Set Space3 := ball 0 1
  have hhigh : (∫ k in Sᶜ, ‖k‖⁻¹ * ‖g k‖ ^ 2) ≤ ∫ k, ‖g k‖ ^ 2 := by
    calc
      _ ≤ ∫ k in Sᶜ, ‖g k‖ ^ 2 := by
        refine setIntegral_mono_on (momentumMass_integrable g).integrableOn (sq_integrable g).integrableOn
          measurableSet_ball.compl fun k hk => ?_
        have hk' : 1 ≤ ‖k‖ := le_of_not_gt
          (by simpa only [S, mem_compl_iff, mem_ball, dist_zero_right] using hk)
        exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ hk')
      _ ≤ _ := setIntegral_le_integral (sq_integrable g) (ae_of_all _ fun k => sq_nonneg ‖g k‖)
  rw [momentumToLp_norm_sq, ← integral_add_compl (s := S) measurableSet_ball (momentumMass_integrable g),
    ← transformSchwartz_integral_sq f]
  exact add_le_add (momentumLow_sq_le_l1 f) hhigh

/-- The chosen compact shell cutoff applied to one real Schwartz test. -/
def cutTest {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (f : Test) : Test :=
  (TerminalShellCut.cutWave_compact hC hR f).toSchwartzMap
    ((TerminalShellCut.shellCut_smooth C R).smul (f.smooth ⊤))

theorem cutTest_apply {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (f : Test) (x : Space3) :
    cutTest hC hR f x = cutWave C R f x := rfl

/-- A real omitted test at every scale. The bound is applied for `R ≥ 64`. -/
def omittedTest (C R : ℝ) (hC : 0 ≤ C) (f : Test) : Test :=
  if hR : 1 ≤ R then f - cutTest hC hR f else 0

theorem omittedTest_apply {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (f : Test) (x : Space3) :
    omittedTest C R hC f x = omittedWave C R f x := by
  rw [omittedTest, dite_eq_left hR, sub_apply, cutTest_apply, TerminalShellCut.omittedWave_eq_sub]

/-- Arbitrarily rapid spatial bounds for the omitted real test imply rapid
errors in both actual oscillator weights on the common terminal window. The
position bound takes the first coordinate derivatives of the omitted test. -/
theorem omittedTest_halfWeights_rapid (C : ℝ) (hC : 0 ≤ C) (f : ℝ → ℝ → Test)
    (hL₁ : ∀ l : ℝ, ∃ A ≥ 0, ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R,
      (∫ x, ‖omittedWave C R (f R d) x‖) ≤ A * R ^ (-l))
    (hL₂ : ∀ l : ℝ, ∃ B ≥ 0, ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R,
      (∫ x, ‖omittedWave C R (f R d) x‖ ^ 2) ≤ B * R ^ (-l))
    (hD : ∀ l : ℝ, ∃ D ≥ 0, ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R,
      (∑ i : Axis, ∫ x, ‖(∂_{axis i} (omittedTest C R hC (f R d))) x‖ ^ 2) ≤ D * R ^ (-l))
    (L : ℝ) :
    ∃ P ≥ 0, ∃ Q ≥ 0, ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R,
      let e := transformSchwartz (omittedTest C R hC (f R d))
      ‖positionToLp e‖ ≤ P * R ^ (-L) ∧ ‖momentumToLp e‖ ≤ Q * R ^ (-L) := by
  obtain ⟨A, hA₀, hA⟩ := hL₁ L
  obtain ⟨B, hB₀, hB⟩ := hL₂ (2 * L)
  obtain ⟨D, hD₀, hD⟩ := hD (2 * L)
  let a := (2 * Real.pi) ^ (-3 / 2 : ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  let P := Real.sqrt (B + D)
  let Q := Real.sqrt (2 * Real.pi * (a * A) ^ 2 + B)
  refine ⟨P, Real.sqrt_nonneg _, Q, Real.sqrt_nonneg _, fun R hR d hd => ?_⟩
  let g := omittedTest C R hC (f R d)
  let u := R ^ (-L)
  have hR₀ : 0 < R := by linarith
  have hu : 0 ≤ u := Real.rpow_nonneg hR₀.le _
  have hu₂ : u ^ 2 = R ^ (-(2 * L)) := by
    dsimp [u]
    rw [← Real.rpow_mul_natCast hR₀.le]
    push_cast
    congr 1
    ring
  have hg : ∀ x, g x = omittedWave C R (f R d) x := omittedTest_apply hC (by linarith) _
  have hmass₁ : (∫ x, ‖g x‖) ≤ A * u := by simp_rw [hg]; exact hA R hR d hd
  have hmass₂ : (∫ x, ‖g x‖ ^ 2) ≤ B * u ^ 2 := by simp_rw [hg, hu₂]; exact hB R hR d hd
  have hderiv : (∑ i : Axis, ∫ x, ‖(∂_{axis i} g) x‖ ^ 2) ≤ D * u ^ 2 := by
    rw [hu₂]
    exact hD R hR d hd
  constructor
  · apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hu)
    refine (positionToLp_sq_le_spatial g).trans ((add_le_add hmass₂ hderiv).trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt (add_nonneg hB₀ hD₀), add_mul]
  · apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hu)
    have hbound : (a * ∫ x, ‖g x‖) ^ 2 ≤ (a * (A * u)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg ha (integral_nonneg fun _ => norm_nonneg _))
        (mul_le_mul_of_nonneg_left hmass₁ ha) 2
    refine (momentumToLp_sq_le_spatial g).trans
      ((add_le_add (mul_le_mul_of_nonneg_left hbound (by positivity)) hmass₂).trans_eq ?_)
    have hQ : Q ^ 2 = 2 * Real.pi * (a * A) ^ 2 + B :=
      Real.sq_sqrt (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hB₀)
    change _ = (Q * u) ^ 2
    rw [mul_pow Q, hQ]
    ring

end QG.Scalar.Evaporation.TerminalShellAmplitude
