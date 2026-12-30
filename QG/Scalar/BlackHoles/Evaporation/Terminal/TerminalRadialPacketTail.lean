import QG.ScalarModel.BlackHoles.Flight
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Squared spatial tails for the positive-sign radial transform of
Volume V `sp:V:det`, on the original Lebesgue distance line. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven

namespace QG.Scalar.Evaporation.TerminalRadialPacketTail

private theorem Bplus_eq_fourier (f : Wave) :
    Bplus f = fun x => 𝓕 f (-x / (2 * Real.pi)) / Real.sqrt (2 * Real.pi) := by
  funext x
  rw [Real.fourier_real_eq_integral_exp_smul, Bplus]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  rw [smul_eq_mul]
  congr 1
  unfold cis
  apply congrArg Complex.exp
  have harg : -2 * Real.pi * p * (-x / (2 * Real.pi)) = x * p := by field_simp [Real.pi_ne_zero]
  rw [harg, mul_comm]

private theorem Bplus_continuous {f : Wave} (hf : Integrable f) : Continuous (Bplus f) := by
  rw [Bplus_eq_fourier]
  have hFourier : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  exact (hFourier.comp (by fun_prop)).div_const _

/-- With the positive transform sign, multiplication by `exp(-i c p)`
centers the distance transform at `c`. -/
theorem Bplus_modulated (f : Wave) (c x : ℝ) :
    Bplus (fun p => cis (-c * p) * f p) x = Bplus f (x - c) := by
  unfold Bplus
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  rw [← mul_assoc]
  congr 1
  unfold cis
  rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  congr 3
  ring

private theorem Bplus_norm_le (f : Wave) (x : ℝ) :
    ‖Bplus f x‖ ≤ (∫ p, ‖f p‖) / Real.sqrt (2 * Real.pi) := by
  unfold Bplus
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with p
  rw [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]

private theorem iteratedDeriv_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (n : ℕ) : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => simpa only [iteratedDeriv_zero] using hf.continuous.integrable_of_hasCompactSupport hc
  | succ n ih =>
    rw [iteratedDeriv_succ']
    exact ih (contDiff_infty_iff_deriv.mp hf).2
      (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_deriv_subset (f := f)))

/-- The frequency derivative budget is the Lebesgue `L¹` norm in the
unmodulated spectrum. -/
def derivativeL1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (n : ℕ) : ℝ := ∫ p, ‖iteratedDeriv n f p‖

theorem derivativeL1_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (n : ℕ) : 0 ≤ derivativeL1 f n :=
  integral_nonneg fun _ => norm_nonneg _

/-- Integrating by parts `n` times against the actual radial transform
uses the full frequency derivative and the physical `2π` normalization. -/
theorem Bplus_weight_norm_le {f : Wave} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (n : ℕ) (x : ℝ) :
    |x| ^ n * ‖Bplus f x‖ ≤ derivativeL1 f n / Real.sqrt (2 * Real.pi) := by
  have hτ : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have cast_scale : (2 * (Real.pi : ℂ)) * ((-x / (2 * Real.pi) : ℝ) : ℂ) = (-x : ℝ) := by
    exact_mod_cast (show (2 * Real.pi) * (-x / (2 * Real.pi)) = -x by field_simp [hτ])
  have hparts : Bplus (iteratedDeriv n f) x = ((-x : ℝ) * Complex.I) ^ n * Bplus f x := by
    simp only [Bplus_eq_fourier, Real.fourier_iteratedDeriv (show ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) f from hf)
      (fun m _ => iteratedDeriv_integrable hf hc m) (by simp : (n : ℕ∞) ≤ ⊤), smul_eq_mul]
    rw [mul_comm _ Complex.I, mul_assoc Complex.I, cast_scale, mul_comm Complex.I, mul_div_assoc]
  have hbound := Bplus_norm_le (iteratedDeriv n f) x
  rw [hparts, norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_neg] at hbound
  exact hbound

private theorem tail_on_right {w : ℝ → ℝ} (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x)
    {n : ℕ} (hn : 0 < n) {A : ℝ} (hWeight : ∀ x, |x| ^ n * w x ≤ A) {margin sign : ℝ} (hm : 0 < margin) (hsign : |sign| = 1) :
    IntegrableOn (fun y => w (sign * y) ^ 2) (Ioi margin) ∧
    (∫ y in Ioi margin, w (sign * y) ^ 2) ≤
      A ^ 2 *
        (margin ^ (1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) := by
  let q := -(2 * (n : ℝ))
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : q < -1 := by dsimp only [q]; linarith
  have hmajor := (integrableOn_Ioi_rpow_of_lt hq hm).const_mul (A ^ 2)
  have hpoint (y : ℝ) (hy : y ∈ Ioi margin) : w (sign * y) ^ 2 ≤ A ^ 2 * y ^ q := by
    have hy₀ : 0 < y := hm.trans hy
    have hp := hWeight (sign * y)
    rw [abs_mul, hsign, one_mul, abs_of_pos hy₀] at hp
    have hle : w (sign * y) ≤ A / y ^ n :=
      (le_div_iff₀ (pow_pos hy₀ _)).mpr (by rw [mul_comm]; exact hp)
    refine (pow_le_pow_left₀ (hw₀ _) hle 2).trans_eq ?_
    rw [div_pow, ← pow_mul, div_eq_mul_inv, show q = -((n * 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hy₀.le, Real.rpow_natCast]
  have hcont : Continuous (fun y => w (sign * y) ^ 2) :=
    (hw.comp (continuous_const.mul continuous_id)).pow _
  have hi : IntegrableOn (fun y => w (sign * y) ^ 2) (Ioi margin) := by
    apply hmajor.mono' hcont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpoint y hy
  refine ⟨hi, (setIntegral_mono_on hi hmajor measurableSet_Ioi hpoint).trans_eq ?_⟩
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hq hm]
  have hpower : q + 1 = 1 - 2 * (n : ℝ) := by unfold q; ring
  rw [hpower, neg_div, ← div_neg, show -(1 - 2 * (n : ℝ)) = 2 * (n : ℝ) - 1 by ring]

private theorem shifted_tail_sq_le {w : ℝ → ℝ} (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x)
    {n : ℕ} (hn : 0 < n) {A : ℝ} (hWeight : ∀ x, |x| ^ n * w x ≤ A) {lo c hi : ℝ} (hlo : lo < c) (hhi : c < hi) :
    IntegrableOn (fun x => w (x - c) ^ 2) (Icc lo hi)ᶜ ∧
    (∫ x in (Icc lo hi)ᶜ, w (x - c) ^ 2) ≤
      A ^ 2 *
        ((c - lo) ^ (1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1) +
          (hi - c) ^ (1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) := by
  obtain ⟨hLeft, hLeftBound⟩ := tail_on_right hw hw₀ hn hWeight (sub_pos.mpr hlo)
    (by norm_num : |(-1 : ℝ)| = 1)
  obtain ⟨hRight, hRightBound⟩ := tail_on_right hw hw₀ hn hWeight (sub_pos.mpr hhi)
    (by norm_num : |(1 : ℝ)| = 1)
  let g : ℝ → ℝ := fun x => w (x - c) ^ 2
  have hpreLeft : (fun x : ℝ => c - x) ⁻¹' Ioi (c - lo) = Iio lo := by
    ext x
    simp
  have hpreRight : (fun x : ℝ => x - c) ⁻¹' Ioi (hi - c) = Ioi hi := by
    ext x
    simp
  have hcompLeft : (fun y => w ((-1 : ℝ) * y) ^ 2) ∘ (fun x => c - x) = g := by
    funext x
    simp [g]
  have hcompRight : (fun y => w ((1 : ℝ) * y) ^ 2) ∘ (fun x => x - c) = g := by
    funext x
    simp [g]
  have mpLeft := (volume : Measure ℝ).measurePreserving_sub_left c
  have mpRight : MeasurePreserving (fun x => x - c) (volume : Measure ℝ) volume := by
    have hneg : (Neg.neg : ℝ → ℝ) ∘ (fun x => c - x) = fun x => x - c :=
      funext fun x => neg_sub c x
    rw [← hneg]
    exact ((volume : Measure ℝ).measurePreserving_neg).comp mpLeft
  have embLeft := (Homeomorph.subLeft c).measurableEmbedding
  have embRight := (Homeomorph.subRight c).measurableEmbedding
  have hiLeft := (mpLeft.integrableOn_comp_preimage embLeft).2 hLeft
  have hiRight := (mpRight.integrableOn_comp_preimage embRight).2 hRight
  rw [hpreLeft, hcompLeft] at hiLeft
  rw [hpreRight, hcompRight] at hiRight
  have heLeft := mpLeft.setIntegral_preimage_emb embLeft (fun y => w ((-1 : ℝ) * y) ^ 2)
    (Ioi (c - lo))
  have heRight := mpRight.setIntegral_preimage_emb embRight (fun y => w ((1 : ℝ) * y) ^ 2)
    (Ioi (hi - c))
  change (∫ x in (fun x => c - x) ⁻¹' Ioi (c - lo),
    ((fun y => w ((-1 : ℝ) * y) ^ 2) ∘ (fun x => c - x)) x) = _ at heLeft
  change (∫ x in (fun x => x - c) ⁻¹' Ioi (hi - c),
    ((fun y => w ((1 : ℝ) * y) ^ 2) ∘ (fun x => x - c)) x) = _ at heRight
  rw [hpreLeft, hcompLeft] at heLeft
  rw [hpreRight, hcompRight] at heRight
  have hsplit : (Icc lo hi)ᶜ = Iio lo ∪ Ioi hi := by
    ext x
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have hdisj : Disjoint (Iio lo) (Ioi hi) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (lt_irrefl x) ((show x < lo from hx).trans (hlo.trans (hhi.trans hy)))
  simp only [hsplit]
  change IntegrableOn g (Iio lo ∪ Ioi hi) ∧ (∫ x in Iio lo ∪ Ioi hi, g x) ≤ _
  refine ⟨hiLeft.union hiRight, ?_⟩
  rw [setIntegral_union hdisj measurableSet_Ioi hiLeft hiRight, heLeft, heRight, mul_add]
  exact add_le_add hLeftBound hRightBound

/-- The squared Lebesgue `L²` tail of the modulated spectrum on the complement
of a closed distance window, with the left and right margins kept separate. -/
theorem modulated_tail_sq_le {f : Wave} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {n : ℕ} (hn : 0 < n) {lo c hi : ℝ} (hlo : lo < c) (hhi : c < hi) :
    IntegrableOn (fun x => ‖Bplus (fun p => cis (-c * p) * f p) x‖ ^ 2) (Icc lo hi)ᶜ ∧
    (∫ x in (Icc lo hi)ᶜ, ‖Bplus (fun p => cis (-c * p) * f p) x‖ ^ 2) ≤
      (derivativeL1 f n / Real.sqrt (2 * Real.pi)) ^ 2 *
        ((c - lo) ^ (1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1) +
          (hi - c) ^ (1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) := by
  simpa only [Bplus_modulated] using shifted_tail_sq_le
    (Bplus_continuous (hf.continuous.integrable_of_hasCompactSupport hc)).norm
    (fun _ => norm_nonneg _) hn (Bplus_weight_norm_le hf hc n) hlo hhi

/-- The common closed distance interval of the terminal detector. -/
def detectorInterval (C R : ℝ) : Set ℝ := Icc (R ^ (5 / 2 : ℝ) / 2) ((C + 1) * R ^ 3)

/-- A weighted distance bound gives a squared Lebesgue tail of order
`R^(2*K + 5/2 - (5 - 2*a)*n)` uniformly over the allowed centers. This also
applies to the norm of a Hilbert-valued transform with all spectators kept. -/
theorem detector_shifted_tail_sq_le {w : ℝ → ℝ} (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x)
    {n : ℕ} (hn : 0 < n) {D : ℝ} (hD : 0 ≤ D)
    (hWeight : ∀ x, |x| ^ n * w x ≤ D / Real.sqrt (2 * Real.pi)) {C R c K B a : ℝ} (hR : 1 ≤ R)
    (hlo : R ^ (5 / 2 : ℝ) ≤ c) (hhi : c ≤ C * R ^ 3)
    (hbudget : D ≤ B * R ^ (K + a * (n : ℝ))) :
    IntegrableOn (fun x => w (x - c) ^ 2)
      (detectorInterval C R)ᶜ ∧
    (∫ x in (detectorInterval C R)ᶜ, w (x - c) ^ 2) ≤
      (2 * (B / Real.sqrt (2 * Real.pi)) ^ 2 /
        ((2 * (n : ℝ) - 1) * (2 : ℝ) ^ (1 - 2 * (n : ℝ)))) *
          R ^ (2 * K + 5 / 2 - (5 - 2 * a) * (n : ℝ)) := by
  let m := R ^ (5 / 2 : ℝ) / 2
  let u := (C + 1) * R ^ 3
  let q := 1 - 2 * (n : ℝ)
  let d := 2 * (n : ℝ) - 1
  let e := K + a * (n : ℝ)
  let amp := (B / Real.sqrt (2 * Real.pi)) ^ 2
  have hR₀ := zero_lt_one.trans_le hR
  have hm : 0 < m := div_pos (Real.rpow_pos_of_pos hR₀ _) (by norm_num)
  have hr : R ^ (5 / 2 : ℝ) ≤ R ^ 3 := by
    rw [← Real.rpow_natCast R 3]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have hLeft : m ≤ c - m := by dsimp only [m]; linarith
  have hRight : m ≤ u - c := by
    dsimp only [u, m]
    rw [add_mul, one_mul]
    linarith [Real.rpow_pos_of_pos hR₀ (5 / 2 : ℝ)]
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : q ≤ 0 := by dsimp only [q]; linarith
  have hd : 0 < d := by dsimp only [d]; linarith
  obtain ⟨hInt, hTail⟩ := shifted_tail_sq_le hw hw₀ hn hWeight
    (sub_pos.mp (hm.trans_le hLeft)) (sub_pos.mp (hm.trans_le hRight))
  refine ⟨hInt, hTail.trans ?_⟩
  change (D / Real.sqrt (2 * Real.pi)) ^ 2 *
      ((c - m) ^ q / d + (u - c) ^ q / d) ≤ _
  have hsum : (c - m) ^ q / d + (u - c) ^ q / d ≤ m ^ q / d + m ^ q / d :=
    add_le_add (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hm hLeft hq) hd.le)
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hm hRight hq) hd.le)
  have hscaled : (D / Real.sqrt (2 * Real.pi)) ^ 2 ≤ amp * R ^ (e * 2) := by
    calc
      _ ≤ (B * R ^ e / Real.sqrt (2 * Real.pi)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hD (Real.sqrt_nonneg _))
          (div_le_div_of_nonneg_right hbudget (Real.sqrt_nonneg _)) 2
      _ = _ := by
        rw [show B * R ^ e / Real.sqrt (2 * Real.pi) =
          (B / Real.sqrt (2 * Real.pi)) * R ^ e by ring, mul_pow,
          ← Real.rpow_natCast (R ^ e) 2, ← Real.rpow_mul hR₀.le]
        rfl
  have hmpow : m ^ q = R ^ ((5 / 2 : ℝ) * q) / (2 : ℝ) ^ q := by
    rw [Real.div_rpow (Real.rpow_nonneg hR₀.le _) (by norm_num) q, ← Real.rpow_mul hR₀.le]
  have hsum₀ : 0 ≤ (c - m) ^ q / d + (u - c) ^ q / d :=
    add_nonneg (div_nonneg (Real.rpow_nonneg (hm.trans_le hLeft).le _) hd.le)
      (div_nonneg (Real.rpow_nonneg (hm.trans_le hRight).le _) hd.le)
  calc
    _ ≤ (amp * R ^ (e * 2)) * (m ^ q / d + m ^ q / d) :=
      mul_le_mul hscaled hsum hsum₀ (by positivity)
    _ = (2 * amp / (d * (2 : ℝ) ^ q)) * (R ^ (e * 2) * R ^ ((5 / 2 : ℝ) * q)) := by
      rw [hmpow]
      field_simp [hd.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) q).ne']
      ring
    _ = _ := by
      rw [← Real.rpow_add hR₀, show e * 2 + (5 / 2 : ℝ) * q =
        2 * K + 5 / 2 - (5 - 2 * a) * (n : ℝ) by dsimp only [e, q]; ring]

/-- At order `n`, the installed `L¹` derivative bound gives a squared Lebesgue
tail of order `R^(2*K + 5/2 - (5 - 2*a)*n)`, uniformly over the allowed centers. -/
theorem detector_tail_sq_le_of_rate {f : Wave} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {n : ℕ} (hn : 0 < n) {C R c K B a : ℝ} (hR : 1 ≤ R)
    (hlo : R ^ (5 / 2 : ℝ) ≤ c) (hhi : c ≤ C * R ^ 3)
    (hbudget : derivativeL1 f n ≤ B * R ^ (K + a * (n : ℝ))) :
    IntegrableOn (fun x => ‖Bplus (fun p => cis (-c * p) * f p) x‖ ^ 2)
      (detectorInterval C R)ᶜ ∧
    (∫ x in (detectorInterval C R)ᶜ, ‖Bplus (fun p => cis (-c * p) * f p) x‖ ^ 2) ≤
      (2 * (B / Real.sqrt (2 * Real.pi)) ^ 2 /
        ((2 * (n : ℝ) - 1) * (2 : ℝ) ^ (1 - 2 * (n : ℝ)))) *
          R ^ (2 * K + 5 / 2 - (5 - 2 * a) * (n : ℝ)) := by
  simpa only [Bplus_modulated] using detector_shifted_tail_sq_le
    (Bplus_continuous (hf.continuous.integrable_of_hasCompactSupport hc)).norm
    (fun _ => norm_nonneg _) hn (derivativeL1_nonneg f n) (Bplus_weight_norm_le hf hc n)
    hR hlo hhi hbudget

/-- Rapid squared Lebesgue tails uniformly over a family of installed spectra
and all detector centers, from the uniform unmodulated derivative budgets. -/
theorem detector_shifted_tail_sq_rapid {ι : Type*} (w : ℝ → ι → ℝ → ℝ)
    (D : ℝ → ι → ℕ → ℝ) (center : ℝ → ι → ℝ)
    (C K a : ℝ) (ha : a < 5 / 2)
    (hcont : ∀ R, 1 ≤ R → ∀ i, Continuous (w R i))
    (hnonneg : ∀ R, 1 ≤ R → ∀ i x, 0 ≤ w R i x)
    (hD : ∀ R, 1 ≤ R → ∀ i n, 0 ≤ D R i n)
    (hWeight : ∀ R, 1 ≤ R → ∀ i n x, |x| ^ n * w R i x ≤ D R i n / Real.sqrt (2 * Real.pi))
    (hcenter : ∀ R, 1 ≤ R → ∀ i, R ^ (5 / 2 : ℝ) ≤ center R i ∧ center R i ≤ C * R ^ 3)
    (hbudget : ∀ n : ℕ, 0 < n → ∃ B ≥ 0, ∀ R, 1 ≤ R → ∀ i,
      D R i n ≤ B * R ^ (K + a * (n : ℝ))) (L : ℝ) :
    ∃ A ≥ 0, ∀ R, 1 ≤ R → ∀ i,
      IntegrableOn (fun x => w R i (x - center R i) ^ 2)
        (detectorInterval C R)ᶜ ∧
      (∫ x in (detectorInterval C R)ᶜ,
        w R i (x - center R i) ^ 2) ≤ A * R ^ (-L) := by
  have hgap : 0 < 5 - 2 * a := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((2 * K + 5 / 2 + L) / (5 - 2 * a)))
  have hn₀ : 0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn₀
  have horder := (div_lt_iff₀ hgap).mp
    ((le_max_right 0 ((2 * K + 5 / 2 + L) / (5 - 2 * a))).trans_lt hn)
  have hexp : 2 * K + 5 / 2 - (5 - 2 * a) * (n : ℝ) ≤ -L := by linarith
  obtain ⟨B, _, hbound⟩ := hbudget n hn₀
  let A := 2 * (B / Real.sqrt (2 * Real.pi)) ^ 2 /
    ((2 * (n : ℝ) - 1) * (2 : ℝ) ^ (1 - 2 * (n : ℝ)))
  have hd : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A, hA, fun R hR i => ?_⟩
  obtain ⟨hlo, hhi⟩ := hcenter R hR i
  obtain ⟨hInt, hTail⟩ := detector_shifted_tail_sq_le (hcont R hR i) (hnonneg R hR i) hn₀ (hD R hR i n)
    (hWeight R hR i n) hR hlo hhi (hbound R hR i)
  exact ⟨hInt, hTail.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hR hexp) hA)⟩

/-- Rapid squared Lebesgue tails uniformly over a family of installed spectra
and all detector centers, from the uniform unmodulated derivative budgets. -/
theorem detector_tail_sq_rapid_of_rate {ι : Type*} (f : ℝ → ι → Wave) (center : ℝ → ι → ℝ)
    (C K a : ℝ) (ha : a < 5 / 2)
    (hsmooth : ∀ R, 1 ≤ R → ∀ i, ContDiff ℝ ∞ (f R i) ∧ HasCompactSupport (f R i))
    (hcenter : ∀ R, 1 ≤ R → ∀ i, R ^ (5 / 2 : ℝ) ≤ center R i ∧ center R i ≤ C * R ^ 3)
    (hbudget : ∀ n : ℕ, 0 < n → ∃ B ≥ 0, ∀ R, 1 ≤ R → ∀ i,
      derivativeL1 (f R i) n ≤ B * R ^ (K + a * (n : ℝ))) (L : ℝ) :
    ∃ A ≥ 0, ∀ R, 1 ≤ R → ∀ i,
      IntegrableOn (fun x => ‖Bplus (fun p => cis (-(center R i) * p) * f R i p) x‖ ^ 2)
        (detectorInterval C R)ᶜ ∧
      (∫ x in (detectorInterval C R)ᶜ,
        ‖Bplus (fun p => cis (-(center R i) * p) * f R i p) x‖ ^ 2) ≤ A * R ^ (-L) := by
  simpa only [Bplus_modulated] using detector_shifted_tail_sq_rapid
    (fun R i x => ‖Bplus (f R i) x‖) (fun R i n => derivativeL1 (f R i) n) center C K a ha
    (fun R hR i => (Bplus_continuous
      ((hsmooth R hR i).1.continuous.integrable_of_hasCompactSupport (hsmooth R hR i).2)).norm)
    (fun _ _ _ _ => norm_nonneg _) (fun _ _ _ _ => derivativeL1_nonneg _ _)
    (fun R hR i => Bplus_weight_norm_le (hsmooth R hR i).1 (hsmooth R hR i).2)
    hcenter hbudget L

/-- At order `n`, the installed `L¹` derivative bound gives a squared Lebesgue
tail of order `R^(2*K + 5/2 - 2*n)`, uniformly over the allowed centers. -/
theorem detector_tail_sq_le {f : Wave} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {n : ℕ} (hn : 0 < n) {C R c K B : ℝ} (hR : 1 ≤ R)
    (hlo : R ^ (5 / 2 : ℝ) ≤ c) (hhi : c ≤ C * R ^ 3)
    (hbudget : derivativeL1 f n ≤ B * R ^ (K + 3 * (n : ℝ) / 2)) :
    IntegrableOn (fun x => ‖Bplus (fun p => cis (-c * p) * f p) x‖ ^ 2)
      (detectorInterval C R)ᶜ ∧
    (∫ x in (detectorInterval C R)ᶜ, ‖Bplus (fun p => cis (-c * p) * f p) x‖ ^ 2) ≤
      (2 * (B / Real.sqrt (2 * Real.pi)) ^ 2 /
        ((2 * (n : ℝ) - 1) * (2 : ℝ) ^ (1 - 2 * (n : ℝ)))) *
          R ^ (2 * K + 5 / 2 - 2 * (n : ℝ)) := by
  have hrate : K + (3 / 2 : ℝ) * (n : ℝ) = K + 3 * (n : ℝ) / 2 := by ring
  simpa only [hrate, show (5 - 2 * (3 / 2) : ℝ) = 2 by norm_num] using
    detector_tail_sq_le_of_rate (a := 3 / 2) hf hc hn hR hlo hhi (hrate ▸ hbudget)

/-- Rapid squared Lebesgue tails uniformly over a family of installed spectra
and all detector centers, from the uniform unmodulated derivative budgets. -/
theorem detector_tail_sq_rapid {ι : Type*} (f : ℝ → ι → Wave) (center : ℝ → ι → ℝ)
    (C K : ℝ)
    (hsmooth : ∀ R, 1 ≤ R → ∀ i, ContDiff ℝ ∞ (f R i) ∧ HasCompactSupport (f R i))
    (hcenter : ∀ R, 1 ≤ R → ∀ i, R ^ (5 / 2 : ℝ) ≤ center R i ∧ center R i ≤ C * R ^ 3)
    (hbudget : ∀ n : ℕ, 0 < n → ∃ B ≥ 0, ∀ R, 1 ≤ R → ∀ i,
      derivativeL1 (f R i) n ≤ B * R ^ (K + 3 * (n : ℝ) / 2)) (L : ℝ) :
    ∃ A ≥ 0, ∀ R, 1 ≤ R → ∀ i,
      IntegrableOn (fun x => ‖Bplus (fun p => cis (-(center R i) * p) * f R i p) x‖ ^ 2)
        (detectorInterval C R)ᶜ ∧
      (∫ x in (detectorInterval C R)ᶜ,
        ‖Bplus (fun p => cis (-(center R i) * p) * f R i p) x‖ ^ 2) ≤ A * R ^ (-L) := by
  apply detector_tail_sq_rapid_of_rate f center C K (3 / 2) (by norm_num)
    hsmooth hcenter _ L
  intro n hn
  obtain ⟨B, hB, hbound⟩ := hbudget n hn
  exact ⟨B, hB, by simpa only [div_mul_eq_mul_div, mul_comm (3 : ℝ)] using hbound⟩

end QG.Scalar.Evaporation.TerminalRadialPacketTail
