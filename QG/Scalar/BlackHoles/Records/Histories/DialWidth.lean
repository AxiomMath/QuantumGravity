import QG.Scalar.BlackHoles.Records.Histories.DialConstruction
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Parseval and the centered tick width for the finite canonical dial. -/

noncomputable section

open scoped Classical InnerProductSpace ComplexConjugate Topology
open Filter MeasureTheory Set Function

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven

private def dilatedBump (g : ℝ → ℝ) (w : ℝ) (q : ℝ) : ℂ := (g (q / w) : ℂ)

private theorem dilatedBump_support {g : ℝ → ℝ} (hg : unitBump g) {w : ℝ} (hw : 0 < w) :
    tsupport (dilatedBump g w) ⊆ Ioo (-w) w := by
  have hclosed : IsClosed {q : ℝ | q / w ∈ tsupport g} :=
    (isClosed_tsupport g).preimage (continuous_id.div_const w)
  have hsubset : support (dilatedBump g w) ⊆ {q : ℝ | q / w ∈ tsupport g} := by
    intro q hq
    exact subset_tsupport _ (fun hz => hq (by simp [dilatedBump, hz]))
  intro q hq
  have h := hg.2.2.2 (closure_minimal hsubset hclosed hq)
  exact ⟨by linarith [(lt_div_iff₀ hw).mp h.1], by simpa using (div_lt_iff₀ hw).mp h.2⟩

private theorem dilatedBump_hasDerivAt {g : ℝ → ℝ} (hg : unitBump g) (w q : ℝ) :
    HasDerivAt (dilatedBump g w) (Complex.ofReal (deriv g (q / w) / w)) q := by
  have hd := ((hg.1 1).differentiable one_ne_zero (q / w)).hasDerivAt
  change HasDerivAt (fun x => Complex.ofReal (g (x / w))) _ _
  simpa only [div_eq_mul_inv, one_mul, Function.comp_apply, id_eq] using
    ((hd.comp q ((hasDerivAt_id q).div_const w)).ofReal_comp)

private theorem dial_integral_sq_dilated {g : ℝ → ℝ} (hg : unitBump g) {w T : ℝ}
    (hw : 0 < w) (hT : 2 * w < T) :
    (∫ x in -T / 2..T / 2, ‖dilatedBump g w x‖ ^ 2) = w := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset]
  · simp_rw [dilatedBump, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Measure.integral_comp_div (fun x => (g x) ^ 2), abs_of_pos hw,
      smul_eq_mul, hg.2.2.1, mul_one]
  · intro q hq
    have hs : q ∈ tsupport (dilatedBump g w) :=
      subset_tsupport _ (fun hz => hq (by simp [hz]))
    have hm := dilatedBump_support hg hw hs
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

private theorem dial_integral_sq_deriv {g : ℝ → ℝ} (hg : unitBump g) {w T : ℝ}
    (hw : 0 < w) (hT : 2 * w < T) :
    (∫ x in -T / 2..T / 2, ‖deriv (dilatedBump g w) x‖ ^ 2) =
      (∫ x, (deriv g x) ^ 2) / w := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset]
  · simp_rw [(dilatedBump_hasDerivAt hg _ _).deriv, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, div_pow]
    rw [integral_div, Measure.integral_comp_div (fun x => (deriv g x) ^ 2), abs_of_pos hw,
      smul_eq_mul]
    field_simp
  · intro q hq
    have hs : q ∈ tsupport (deriv (dilatedBump g w)) :=
      subset_tsupport _ (fun hz => hq (by simp [hz]))
    have hm := dilatedBump_support hg hw (tsupport_deriv_subset hs)
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

private theorem fourierCoeffOn_deriv_eq {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : Differentiable ℝ f) (hd : Continuous (deriv f)) (he : f b = f a) (n : ℤ) :
    fourierCoeffOn hab (deriv f) n =
      (2 * Real.pi * Complex.I * (n : ℂ) / (b - a)) * fourierCoeffOn hab f n := by
  by_cases hn : n = 0
  · subst n
    rw [fourierCoeffOn_eq_integral]
    simp only [Int.cast_zero, mul_zero, zero_div, neg_zero, fourier_zero, one_smul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hf x).hasDerivAt)
      (hd.intervalIntegrable _ _), he, sub_self, smul_zero, zero_mul]
  have h := fourierCoeffOn_of_hasDerivAt hab hn (fun x _ => (hf x).hasDerivAt)
    (hd.intervalIntegrable _ _)
  rw [he, sub_self, mul_zero, zero_sub] at h
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hba : (b : ℂ) - a ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hab.ne')
  rw [h]
  field_simp [hp, Complex.I_ne_zero, hn', hba]

/-- Frequency measured relative to the central tick, before restriction to the finite band. -/
def dialCenteredFreq (T : ℝ) (n : ℤ) : ℝ := 2 * Real.pi * n / T

private theorem norm_sq_fourierCoeffOn_deriv {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : Differentiable ℝ f) (hd : Continuous (deriv f)) (he : f b = f a) (n : ℤ) :
    ‖fourierCoeffOn hab (deriv f) n‖ ^ 2 =
      dialCenteredFreq (b - a) n ^ 2 * ‖fourierCoeffOn hab f n‖ ^ 2 := by
  rw [fourierCoeffOn_deriv_eq hab hf hd he, norm_mul, mul_pow]
  congr 1
  have hh : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / ((b : ℂ) - a)) =
      Complex.ofReal (dialCenteredFreq (b - a) n) * Complex.I := by
    push_cast [dialCenteredFreq]
    ring
  rw [hh, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem dial_period_lt {T : ℝ} (hT : 0 < T) : -T / 2 < T / 2 := by linarith

private def periodCoeff (g : ℝ → ℝ) (w T : ℝ) (hT : 0 < T) (n : ℤ) : ℂ :=
  fourierCoeffOn (dial_period_lt hT) (dilatedBump g w) n

/-- Parseval and its derivative version on the full centered frequency lattice. -/
private theorem dial_period_parseval {g : ℝ → ℝ} (hg : unitBump g) {w T : ℝ}
    (hw : 0 < w) (hT : 0 < T) (hs : 2 * w < T) :
    HasSum (fun n => ‖periodCoeff g w T hT n‖ ^ 2) (w / T) ∧
    HasSum (fun n => dialCenteredFreq T n ^ 2 * ‖periodCoeff g w T hT n‖ ^ 2)
      ((∫ x, (deriv g x) ^ 2) / (w * T)) := by
  let f := dilatedBump g w
  have hsm : ContDiff ℝ 1 f := Complex.ofRealCLM.contDiff.comp
    ((hg.1 1).comp (contDiff_id.div_const _))
  have hcompact : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) ((dilatedBump_support hg hw).trans Ioo_subset_Icc_self)
  have hder := hsm.continuous_deriv le_rfl
  have hmem : MemLp f 2 (volume.restrict (Ioc (-T / 2) (T / 2))) :=
    (hsm.continuous.memLp_of_hasCompactSupport (μ := volume) hcompact).restrict _
  have hmem' : MemLp (deriv f) 2 (volume.restrict (Ioc (-T / 2) (T / 2))) :=
    (hder.memLp_of_hasCompactSupport (μ := volume) hcompact.deriv).restrict _
  have hend : f (T / 2) = f (-T / 2) := by
    have hz (x : ℝ) (hx : x ∉ Ioo (-w) w) : f x = 0 :=
      notMem_support.mp (fun h => hx (dilatedBump_support hg hw (subset_tsupport _ h)))
    rw [hz _ (fun h => by linarith [h.2]), hz _ (fun h => by linarith [h.1])]
  have hlen : T / 2 - (-T / 2) = T := by ring
  have hmass := hasSum_sq_fourierCoeffOn (dial_period_lt hT) hmem
  have hmom := hasSum_sq_fourierCoeffOn (dial_period_lt hT) hmem'
  simp_rw [norm_sq_fourierCoeffOn_deriv (dial_period_lt hT)
    (hsm.differentiable one_ne_zero) hder hend, hlen] at hmom
  rw [show (∫ x in -T / 2..T / 2, ‖deriv f x‖ ^ 2) = _ from dial_integral_sq_deriv hg hw hs,
    smul_eq_mul, show T⁻¹ * ((∫ x, (deriv g x) ^ 2) / w) =
      (∫ x, (deriv g x) ^ 2) / (w * T) by field_simp] at hmom
  rw [show (∫ x in -T / 2..T / 2, ‖f x‖ ^ 2) = _ from dial_integral_sq_dilated hg hw hs,
    hlen, smul_eq_mul, mul_comm, ← div_eq_mul_inv] at hmass
  exact ⟨hmass, hmom⟩


/-- The unnormalized dial coefficients, extended to every centered frequency. -/
def dialCenteredCoefficient (g : ℝ → ℝ) (w T : ℝ) (n : ℤ) : ℂ :=
  (∫ q in -T / 2..T / 2, dilatedBump g w q * cis (-(dialCenteredFreq T n) * q)) /
    Real.sqrt (w * T)

/-- The fixed squared (L^2) norm of the unscaled bump derivative. -/
def dialGuideDerivativeEnergy : ℝ := ∫ x, (deriv nonnegativeGuide x) ^ 2

private theorem dial_coeff_eq_period (g : ℝ → ℝ) {w T : ℝ}
    (hw : 0 < w) (hT : 0 < T) (n : ℤ) :
    dialCenteredCoefficient g w T n =
      Complex.ofReal (T / Real.sqrt (w * T)) * periodCoeff g w T hT n := by
  have hlen : T / 2 - (-T / 2) = T := by ring
  have hphase (q : ℝ) : fourier (-n) (q : AddCircle (T / 2 - (-T / 2))) =
      cis (-(dialCenteredFreq T n) * q) := by
    rw [fourier_coe_apply, cis, hlen]
    congr 1
    push_cast [dialCenteredFreq]
    ring
  rw [periodCoeff, fourierCoeffOn_eq_integral]
  simp_rw [hphase, hlen, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
  unfold dialCenteredCoefficient
  have hint : (∫ x in -T / 2..T / 2, cis (-dialCenteredFreq T n * x) * dilatedBump g w x) =
      ∫ x in -T / 2..T / 2, dilatedBump g w x * cis (-dialCenteredFreq T n * x) := by
    simp_rw [mul_comm (cis _)]
  rw [hint]
  change _ = Complex.ofReal (T / Real.sqrt (w * T)) * (Complex.ofReal (1 / T) * _)
  push_cast
  have hTc : Complex.ofReal T ≠ 0 := by exact_mod_cast hT.ne'
  have hs : Complex.ofReal (Real.sqrt (w * T)) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (mul_pos hw hT)).ne'
  field_simp [hTc, hs]

private theorem dial_coeff_norm_sq (g : ℝ → ℝ) {w T : ℝ}
    (hw : 0 < w) (hT : 0 < T) (n : ℤ) :
    ‖dialCenteredCoefficient g w T n‖ ^ 2 = T / w * ‖periodCoeff g w T hT n‖ ^ 2 := by
  rw [dial_coeff_eq_period g hw hT, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, div_pow, Real.sq_sqrt (mul_pos hw hT).le]
  congr 1
  field_simp

/-- The full centered coefficient vector has unit mass and second moment given
by the squared (L^2) derivative norm divided by the squared width. -/
theorem dialCentered_parseval {w T : ℝ} (hw : 0 < w) (hs : 2 * w < T) :
    HasSum (fun n => ‖dialCenteredCoefficient nonnegativeGuide w T n‖ ^ 2) 1 ∧
    HasSum (fun n => dialCenteredFreq T n ^ 2 *
      ‖dialCenteredCoefficient nonnegativeGuide w T n‖ ^ 2) (dialGuideDerivativeEnergy / w ^ 2) := by
  have hT : 0 < T := by linarith
  obtain ⟨hm, hd⟩ := dial_period_parseval nonnegativeGuide_spec.1 hw hT hs
  have hm' := hm.mul_left (T / w)
  have hd' := hd.mul_left (T / w)
  have hmass : T / w * (w / T) = 1 := by field_simp
  have hmoment : T / w * ((∫ x, (deriv nonnegativeGuide x) ^ 2) / (w * T)) =
      dialGuideDerivativeEnergy / w ^ 2 := by
    unfold dialGuideDerivativeEnergy
    field_simp
  constructor
  · simpa only [dial_coeff_norm_sq nonnegativeGuide hw hT, hmass] using hm'
  · simpa only [dial_coeff_norm_sq nonnegativeGuide hw hT, hmoment, mul_left_comm (T / w)] using hd'

theorem resonantDial_centered_modePrice {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    modePrice (resonantDialPeriod R m) j - central R =
      dialCenteredFreq (resonantDialPeriod R m) ((j : ℤ) - m) := by
  have hc := resonantDialPeriod_middle_price hR hm
  unfold modePrice at hc ⊢
  simp only [dialCenteredFreq, Int.cast_sub, Int.cast_natCast, mul_sub, sub_div]
  linarith

theorem resonantDial_fourier_coefficient {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    dialFourierCoefficient nonnegativeGuide R (resonantDialPeriod R m) j =
      dialCenteredCoefficient nonnegativeGuide (width R) (resonantDialPeriod R m) ((j : ℤ) - m) := by
  rw [dialFourierCoefficient, dialCenteredCoefficient, show central R - modePrice (resonantDialPeriod R m) j =
    -dialCenteredFreq (resonantDialPeriod R m) ((j : ℤ) - m) by
      rw [← resonantDial_centered_modePrice hR hm]; ring]
  rfl

private theorem dialMode_pos (R lower : ℝ) : 0 < resonantDialMode R lower := by
  unfold resonantDialMode
  omega

private def finiteCenteredMode (R : ℝ) (m : ℕ) :
    Fin (dimension R (resonantDialPeriod R m)) ↪ ℤ where
  toFun j := (j.val : ℤ) - m
  inj' := by
    intro j k h
    change (j.val : ℤ) - (m : ℤ) = (k.val : ℤ) - (m : ℤ) at h
    apply Fin.ext
    omega

private theorem outside_finiteCenteredMode {R : ℝ} (hR : 0 < R) {m : ℕ} {n : ℤ}
    (hn : n ∉ Finset.univ.map (finiteCenteredMode R m)) : (m : ℤ) ≤ |n| := by
  by_contra! h
  have hle : -(m : ℤ) ≤ n ∧ n ≤ m := by
    have := abs_lt.mp h
    omega
  have hd := resonantDialPeriod_dimension hR m
  let j : Fin (dimension R (resonantDialPeriod R m)) := ⟨(n + m).toNat, by omega⟩
  apply hn
  exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, by
    change ((n + (m : ℤ)).toNat : ℤ) - m = n
    omega⟩

private theorem center_sq_le_outside {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m)
    {n : ℤ} (hn : n ∉ Finset.univ.map (finiteCenteredMode R m)) :
    central R ^ 2 ≤ dialCenteredFreq (resonantDialPeriod R m) n ^ 2 := by
  let T := resonantDialPeriod R m
  have hT := resonantDialPeriod_pos hR hm
  have hc : 0 < central R := Real.rpow_pos_of_pos hR _
  have hfac : 0 < 2 * Real.pi / T := div_pos (by positivity) hT
  have hcast : (m : ℝ) ≤ |(n : ℝ)| := by
    exact_mod_cast (outside_finiteCenteredMode hR hn)
  have hfreq : dialCenteredFreq T n = (2 * Real.pi / T) * (n : ℝ) := by
    unfold dialCenteredFreq
    ring
  apply sq_le_sq.mpr
  rw [abs_of_pos hc, hfreq, abs_mul, abs_of_pos hfac, ← resonantDialPeriod_middle_price hR hm]
  simpa only [modePrice, div_mul_eq_mul_div] using mul_le_mul_of_nonneg_left hcast hfac.le

/-- The actual finite dial coefficients retain the derivative moment bound.
The omitted mass is controlled by that same moment and the central cutoff. -/
theorem resonantDial_retained_fourier_bounds {R : ℝ} (hR : 0 < R) (lower : ℝ) :
    let ξ := resonantDial R lower hR
    let A := dialFourierCoefficient nonnegativeGuide R ξ.T
    (∑ j : Fin (dimension R ξ.T), (modePrice ξ.T j.val - central R) ^ 2 * ‖A j.val‖ ^ 2) ≤
      dialGuideDerivativeEnergy / width R ^ 2 ∧
    central R ^ 2 * (1 - ∑ j : Fin (dimension R ξ.T), ‖A j.val‖ ^ 2) ≤
      dialGuideDerivativeEnergy / width R ^ 2 := by
  let m := resonantDialMode R lower
  let T := resonantDialPeriod R m
  let w := width R
  have hw : 0 < w := Real.rpow_pos_of_pos hR _
  have hm : 0 < m := dialMode_pos R lower
  have hs : 2 * w < T := (le_max_right lower (2 * w)).trans_lt
    (resonantDialPeriod_bounds hR lower).1
  let e := finiteCenteredMode R m
  let s : Finset ℤ := Finset.univ.map e
  let a (n : ℤ) : ℝ := ‖dialCenteredCoefficient nonnegativeGuide w T n‖ ^ 2
  let b (n : ℤ) : ℝ := dialCenteredFreq T n ^ 2 * a n
  let M := dialGuideDerivativeEnergy / w ^ 2
  obtain ⟨ha, hb⟩ := dialCentered_parseval hw hs
  have ha : HasSum a 1 := ha
  have hb : HasSum b M := hb
  have hb_nonneg (n : ℤ) : 0 ≤ b n := by dsimp [a, b]; positivity
  have hsum : (∑ n ∈ s, b n) ≤ M := by
    rw [← hb.tsum_eq]
    exact hb.summable.sum_le_tsum s (fun n _ => hb_nonneg n)
  have htail : central R ^ 2 * (1 - ∑ n ∈ s, a n) ≤ M := by
    have has := ha.summable.sum_add_tsum_compl (s := s)
    have hbs := hb.summable.sum_add_tsum_compl (s := s)
    rw [ha.tsum_eq] at has
    rw [hb.tsum_eq] at hbs
    have hineq (n : ↥((↑s : Set ℤ)ᶜ)) : central R ^ 2 * a n ≤ b n :=
      mul_le_mul_of_nonneg_right (center_sq_le_outside hR hm n.property) (sq_nonneg _)
    have hsa : Summable (fun n : ↥((↑s : Set ℤ)ᶜ) => a n) :=
      ha.summable.comp_injective Subtype.val_injective
    have hsb : Summable (fun n : ↥((↑s : Set ℤ)ᶜ) => b n) :=
      hb.summable.comp_injective Subtype.val_injective
    have htails := (hsa.mul_left (central R ^ 2)).tsum_le_tsum hineq hsb
    rw [tsum_mul_left] at htails
    have hab : 1 - ∑ n ∈ s, a n = ∑' n : ↥((↑s : Set ℤ)ᶜ), a n := by linarith
    rw [hab]
    exact htails.trans (by linarith [Finset.sum_nonneg (fun n (_ : n ∈ s) => hb_nonneg n)])
  change (∑ j : Fin (dimension R T), (modePrice T j.val - central R) ^ 2 *
    ‖dialFourierCoefficient nonnegativeGuide R T j.val‖ ^ 2) ≤ M ∧
    central R ^ 2 * (1 - ∑ j : Fin (dimension R T),
      ‖dialFourierCoefficient nonnegativeGuide R T j.val‖ ^ 2) ≤ M
  dsimp only [T]
  simp_rw [resonantDial_centered_modePrice hR hm, resonantDial_fourier_coefficient hR hm]
  rw [show (∑ j : Fin (dimension R T), dialCenteredFreq T ((j.val : ℤ) - m) ^ 2 *
      ‖dialCenteredCoefficient nonnegativeGuide w T ((j.val : ℤ) - m)‖ ^ 2) =
      ∑ n ∈ s, b n by rw [show s = Finset.univ.map e from rfl, Finset.sum_map]; rfl,
    show (∑ j : Fin (dimension R T), ‖dialCenteredCoefficient nonnegativeGuide w T
      ((j.val : ℤ) - m)‖ ^ 2) = ∑ n ∈ s, a n by
        rw [show s = Finset.univ.map e from rfl, Finset.sum_map]; rfl]
  exact ⟨hsum, htail⟩

/-- The retained squared norm is at least one half once the frequency cutoff
exceeds the stated derivative energy threshold. -/
theorem resonantDial_retained_mass_half {R : ℝ} (hR : 0 < R) (lower : ℝ)
    (hcut : 2 * dialGuideDerivativeEnergy ≤ (width R * central R) ^ 2) :
    let ξ := resonantDial R lower hR
    (1 / 2 : ℝ) ≤ ∑ j : Fin (dimension R ξ.T),
      ‖dialFourierCoefficient nonnegativeGuide R ξ.T j.val‖ ^ 2 := by
  let ξ := resonantDial R lower hR
  let A := dialFourierCoefficient nonnegativeGuide R ξ.T
  let mass := ∑ j : Fin (dimension R ξ.T), ‖A j.val‖ ^ 2
  have ht : central R ^ 2 * (1 - mass) ≤ dialGuideDerivativeEnergy / width R ^ 2 :=
    (resonantDial_retained_fourier_bounds hR lower).2
  have hw : 0 < width R := Real.rpow_pos_of_pos hR _
  have hc : 0 < central R := Real.rpow_pos_of_pos hR _
  rw [mul_pow] at hcut
  have hdiv : dialGuideDerivativeEnergy / width R ^ 2 ≤ central R ^ 2 / 2 := by
    apply (div_le_iff₀ (pow_pos hw 2)).2
    nlinarith
  have h := ht.trans hdiv
  have hmul : central R ^ 2 * (1 - mass) ≤ central R ^ 2 * (1 / 2) := by
    linarith
  have := (mul_le_mul_iff_right₀ (pow_pos hc 2)).mp hmul
  change 1 / 2 ≤ mass
  linarith

private theorem norm_sq_tick_centered {R : ℝ} (ξ : Dial R) (c : ℝ) :
    ‖tick ξ ξ.state - c • ξ.state‖ ^ 2 =
      ∑ j : Fin (dimension R ξ.T), (modePrice ξ.T j.val - c) ^ 2 * ‖⟪ket j,ξ.state⟫_ℂ‖ ^ 2 := by
  let I := Fin (dimension R ξ.T)
  let B := EuclideanSpace.basisFun I ℂ
  rw [← B.sum_sq_norm_inner_right (tick ξ ξ.state - c • ξ.state)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hket (k : I) : ⟪ket j,ket k⟫_ℂ = if j = k then 1 else 0 := B.inner_eq_ite j k
  have hdiag (k : I) : ⟪ket j, (diag k) ξ.state⟫_ℂ =
      if j = k then ⟪ket k,ξ.state⟫_ℂ else 0 := by
    rw [diag, mu, ScalarModel.outer, InnerProductSpace.rankOne_apply, inner_smul_right, hket]
    split <;> simp
  have hcoord : ⟪ket j, tick ξ ξ.state - c • ξ.state⟫_ℂ =
      Complex.ofReal (modePrice ξ.T j.val - c) * ⟪ket j,ξ.state⟫_ℂ := by
    simp only [tick, sum_apply, smul_apply, inner_sub_right, inner_sum,
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
      hdiag, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    change Complex.ofReal (modePrice ξ.T j.val) * ⟪ket j,ξ.state⟫_ℂ -
      Complex.ofReal c * ⟪ket j,ξ.state⟫_ℂ = _
    rw [Complex.ofReal_sub, sub_mul]
  change ‖⟪ket j, tick ξ ξ.state - c • ξ.state⟫_ℂ‖ ^ 2 = _
  rw [hcoord, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem resonantDial_variance_of_cutoff {R : ℝ} (hR : 0 < R) (lower : ℝ)
    (hcut : 2 * dialGuideDerivativeEnergy ≤ (width R * central R) ^ 2) :
    let ξ := resonantDial R lower hR
    ‖tick ξ ξ.state - central R • ξ.state‖ ^ 2 ≤ 2 * (dialGuideDerivativeEnergy / width R ^ 2) := by
  let ξ := resonantDial R lower hR
  let A := dialFourierCoefficient nonnegativeGuide R ξ.T
  let mass := ∑ j : Fin (dimension R ξ.T), ‖A j.val‖ ^ 2
  let moment := ∑ j : Fin (dimension R ξ.T), (modePrice ξ.T j.val - central R) ^ 2 * ‖A j.val‖ ^ 2
  have hmass : (1 / 2 : ℝ) ≤ mass := resonantDial_retained_mass_half hR lower hcut
  have hmom : moment ≤ dialGuideDerivativeEnergy / width R ^ 2 :=
    (resonantDial_retained_fourier_bounds hR lower).1
  obtain ⟨hnorm, k, hk, hcoef⟩ := ξ.initial
  have hcoeff (j : Fin (dimension R ξ.T)) :
      ‖⟪ket j,ξ.state⟫_ℂ‖ ^ 2 = k ^ 2 * ‖A j.val‖ ^ 2 := by
    rw [hcoef, mul_div_assoc]
    change ‖Complex.ofReal k * A j.val‖ ^ 2 = _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnormsum : ∑ j : Fin (dimension R ξ.T), ‖⟪ket j,ξ.state⟫_ℂ‖ ^ 2 = 1 := by
    change (∑ j, ‖⟪EuclideanSpace.basisFun _ ℂ j,ξ.state⟫_ℂ‖ ^ 2) = 1
    rw [OrthonormalBasis.sum_sq_norm_inner_right, hnorm, one_pow]
  simp_rw [hcoeff, ← Finset.mul_sum] at hnormsum
  have hkmass : k ^ 2 * mass = 1 := hnormsum
  have hk2 : k ^ 2 ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left hmass (sq_nonneg k)
    linarith
  have hmom_nonneg : 0 ≤ moment := Finset.sum_nonneg (fun _ _ => by positivity)
  change ‖tick ξ ξ.state - central R • ξ.state‖ ^ 2 ≤ _
  rw [norm_sq_tick_centered]
  simp_rw [hcoeff, mul_left_comm _ (k ^ 2), ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_right hk2 hmom_nonneg).trans (mul_le_mul_of_nonneg_left hmom (by norm_num))

private theorem eventually_dial_cutoff :
    ∀ᶠ R : ℝ in atTop, 2 * dialGuideDerivativeEnergy ≤ (width R * central R) ^ 2 := by
  have hlim := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 32 by norm_num)
  have hev := (tendsto_atTop.mp hlim) (Real.sqrt (2 * dialGuideDerivativeEnergy))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hev] with R hR hlarge
  have henergy : 0 ≤ dialGuideDerivativeEnergy := integral_nonneg (fun _ => sq_nonneg _)
  have hpow : width R * central R = R ^ (1 / 32 : ℝ) := by
    unfold width central
    rw [← Real.rpow_add (zero_lt_one.trans_le hR)]
    norm_num
  rw [hpow, ← Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) henergy)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hlarge 2

/-- Eventually the finite positive band retains at least half the full
squared coefficient norm, uniformly over the lower date budget. -/
theorem eventually_resonantDial_retained_mass_half :
    ∀ᶠ R : ℝ in atTop, ∀ (hR : 0 < R) (lower : ℝ),
      let ξ := resonantDial R lower hR
      (1 / 2 : ℝ) ≤ ∑ j : Fin (dimension R ξ.T),
        ‖dialFourierCoefficient nonnegativeGuide R ξ.T j.val‖ ^ 2 := by
  filter_upwards [eventually_dial_cutoff] with R hcut hR lower
  exact resonantDial_retained_mass_half hR lower hcut

/-- The canonical resonant dial has rms tick width bounded by a single
constant divided by its width, uniformly over all lower date budgets. -/
theorem eventually_resonantDial_rms :
    ∃ C > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ (hR : 0 < R) (lower : ℝ),
      let ξ := resonantDial R lower hR
      ‖tick ξ ξ.state - (ev ξ.state (tick ξ)).re • ξ.state‖ ≤ C / width R := by
  have henergy : 0 ≤ dialGuideDerivativeEnergy := integral_nonneg (fun _ => sq_nonneg _)
  let C := Real.sqrt (2 * dialGuideDerivativeEnergy + 1)
  have hC : 0 < C := Real.sqrt_pos.2 (by linarith)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_dial_cutoff] with R hcut hR lower
  let ξ := resonantDial R lower hR
  have hw : 0 < width R := Real.rpow_pos_of_pos hR _
  have hv := resonantDial_variance_of_cutoff hR lower hcut
  change ‖tick ξ ξ.state - (ev ξ.state (tick ξ)).re • ξ.state‖ ≤ C / width R
  rw [resonantDial_mean hR lower]
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg hC.le hw.le)).mp
  refine hv.trans ?_
  rw [div_pow, show C ^ 2 = 2 * dialGuideDerivativeEnergy + 1 from Real.sq_sqrt (by linarith),
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

end QG.Scalar.Records
