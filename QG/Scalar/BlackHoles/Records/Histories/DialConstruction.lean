import QG.ScalarModel.BlackHoles.Autonomous
import QG.Scalar.BlackHoles.Records.Histories.GuidePositive

/-! The normalized positive-band dial at a period resonant with its central tick. -/

noncomputable section

open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven
open MeasureTheory Set

private theorem dial_central_pos {R : ℝ} (hR : 0 < R) : 0 < central R :=
  Real.rpow_pos_of_pos hR _

private theorem dial_width_pos {R : ℝ} (hR : 0 < R) : 0 < width R :=
  Real.rpow_pos_of_pos hR _

/-- Resonance puts the central frequency exactly on the mode numbered m. -/
def resonantDialPeriod (R : ℝ) (m : ℕ) : ℝ :=
  2 * Real.pi * m / central R

/-- Select the first resonant mode whose period clears the requested date
and the full dial support. -/
def resonantDialMode (R lower : ℝ) : ℕ :=
  ⌊max lower (2 * width R) * central R / (2 * Real.pi)⌋₊ + 1

private theorem resonantDialMode_pos (R lower : ℝ) : 0 < resonantDialMode R lower := by
  unfold resonantDialMode
  omega

/-- The selected period strictly clears both lower bounds. Its excess over
their maximum is at most one period increment. -/
theorem resonantDialPeriod_bounds {R : ℝ} (hR : 0 < R) (lower : ℝ) :
    let T := resonantDialPeriod R (resonantDialMode R lower)
    max lower (2 * width R) < T ∧ T ≤ max lower (2 * width R) + 2 * Real.pi / central R := by
  let b := max lower (2 * width R)
  let a := b * central R / (2 * Real.pi)
  have hc := dial_central_pos hR
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hb : 0 ≤ b := (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (dial_width_pos hR).le).trans
    (le_max_right lower _)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hb hc.le) hp.le
  have hl := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one a)
  have hu := (le_div_iff₀ hp).mp (Nat.floor_le ha)
  change b < (2 * Real.pi) * (↑(⌊a⌋₊ + 1) : ℝ) / central R ∧
    (2 * Real.pi) * (↑(⌊a⌋₊ + 1) : ℝ) / central R ≤ b + 2 * Real.pi / central R
  simp only [Nat.cast_add, Nat.cast_one]
  constructor
  · exact (lt_div_iff₀ hc).2 (by linarith)
  · apply (div_le_iff₀ hc).2
    rw [add_mul, div_mul_cancel₀ _ hc.ne']
    linarith

theorem resonantDialPeriod_pos {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m) :
    0 < resonantDialPeriod R m :=
  div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by exact_mod_cast hm)) (dial_central_pos hR)

theorem resonantDialPeriod_dimension {R : ℝ} (hR : 0 < R) (m : ℕ) :
    dimension R (resonantDialPeriod R m) = 2 * m + 1 := by
  unfold dimension resonantDialPeriod
  rw [div_mul_cancel₀ _ (dial_central_pos hR).ne']
  have hcalc : 2 * Real.pi * (m : ℝ) / Real.pi = (↑(2 * m) : ℝ) := by
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [hcalc, Nat.floor_natCast]

theorem resonantDialPeriod_middle_price {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m) :
    modePrice (resonantDialPeriod R m) m = central R := by
  unfold modePrice resonantDialPeriod
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [(dial_central_pos hR).ne', Real.pi_ne_zero, hm']

/-- The coefficient of the projected bump before finite-band normalization. -/
def dialFourierCoefficient (g : ℝ → ℝ) (R T : ℝ) (j : ℕ) : ℂ :=
  (∫ q in -T/2..T/2, (g (q/width R) : ℂ) * cis ((central R-modePrice T j)*q)) /
    Real.sqrt (width R*T)

private theorem dialFourier_middle_nonzero {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m) :
    dialFourierCoefficient nonnegativeGuide R (resonantDialPeriod R m) m ≠ 0 := by
  let T := resonantDialPeriod R m
  have hT : 0 < T := resonantDialPeriod_pos hR hm
  have hc : Continuous (fun q : ℝ => nonnegativeGuide (q / width R)) :=
    (nonnegativeGuide_spec.1.1 0).continuous.comp (continuous_id.div_const _)
  have hi : 0 < ∫ q in -T/2..T/2, nonnegativeGuide (q / width R) := by
    apply intervalIntegral.integral_pos (by linarith) hc.continuousOn
    · exact fun q _ => nonnegativeGuide_spec.2.1 _
    · refine ⟨0, ⟨by linarith, by linarith⟩, ?_⟩
      simpa only [zero_div] using nonnegativeGuide_spec.2.2
  have hrs : 0 < Real.sqrt (width R * T) :=
    Real.sqrt_pos.2 (mul_pos (dial_width_pos hR) hT)
  unfold dialFourierCoefficient
  rw [resonantDialPeriod_middle_price hR hm, sub_self]
  simp only [zero_mul, cis, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    intervalIntegral.integral_ofReal]
  exact div_ne_zero (by exact_mod_cast hi.ne') (by exact_mod_cast hrs.ne')

/-- A canonical dial at a fixed positive resonant index, normalized in the
actual finite Hilbert space. -/
def resonantDialAt {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m) : Dial R := by
  let T := resonantDialPeriod R m
  let y : (Dits (dimension R T)).E := WithLp.toLp 2
    (fun j : Fin (dimension R T) => dialFourierCoefficient nonnegativeGuide R T j.val)
  have hcoeff (j : Fin (dimension R T)) : ⟪ket j,y⟫_ℂ =
      dialFourierCoefficient nonnegativeGuide R T j.val :=
    EuclideanSpace.basisFun_inner _ _ _ j
  let mid : Fin (dimension R T) := ⟨m, by rw [resonantDialPeriod_dimension hR m]; omega⟩
  have hnonzero : y ≠ 0 := by
    intro hzero
    apply dialFourier_middle_nonzero hR hm
    change dialFourierCoefficient nonnegativeGuide R T mid.val = 0
    rw [← hcoeff, hzero, inner_zero_right]
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hnonzero
  refine ⟨T, resonantDialPeriod_pos hR hm, nonnegativeGuide, nonnegativeGuide_spec.1,
    ((‖y‖⁻¹ : ℝ) : ℂ) • y, ?_⟩
  refine ⟨?_, ‖y‖⁻¹, inv_pos.mpr hyn, fun j => ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hyn.le),
      inv_mul_cancel₀ hyn.ne']
  · rw [inner_smul_right, hcoeff]
    unfold dialFourierCoefficient
    rw [mul_div_assoc]

/-- A canonical dial clearing the requested date and the whole bump support. -/
def resonantDial (R lower : ℝ) (hR : 0 < R) : Dial R :=
  resonantDialAt hR (resonantDialMode_pos R lower)

theorem resonantDial_dimension {R : ℝ} (hR : 0 < R) (lower : ℝ) :
    dimension R (resonantDial R lower hR).T = 2 * resonantDialMode R lower + 1 :=
  resonantDialPeriod_dimension hR _

theorem resonantDial_middle_nonzero {R : ℝ} (hR : 0 < R) (lower : ℝ) :
    let ξ := resonantDial R lower hR
    ∃ j : Fin (dimension R ξ.T), j.val = resonantDialMode R lower ∧ ⟪ket j,ξ.state⟫_ℂ ≠ 0 := by
  let ξ := resonantDial R lower hR
  let m := resonantDialMode R lower
  let j : Fin (dimension R ξ.T) := ⟨m, by rw [resonantDial_dimension hR lower]; dsimp only [m]; omega⟩
  obtain ⟨_, k, hk, hcoef⟩ := ξ.initial
  refine ⟨j, rfl, ?_⟩
  rw [hcoef, mul_div_assoc]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne') (dialFourier_middle_nonzero hR
    (resonantDialMode_pos R lower))

theorem resonantDial_upper_of_rpow {R e lower : ℝ} (hR : 1 ≤ R) (he : 0 ≤ e)
    (hlower : lower ≤ R ^ e) :
    (resonantDial R lower (zero_lt_one.trans_le hR)).T ≤ (2 + 2 * Real.pi) * R ^ e := by
  have hw : width R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
  have hc : 1 ≤ central R := Real.one_le_rpow hR (by norm_num)
  have hp : 0 ≤ 2 * Real.pi := mul_nonneg (by norm_num) Real.pi_nonneg
  have heR : 1 ≤ R ^ e := Real.one_le_rpow hR he
  have hm : max lower (2 * width R) ≤ 2 * R ^ e := max_le
    (hlower.trans (by linarith)) (by linarith)
  have hd : 2 * Real.pi / central R ≤ 2 * Real.pi * R ^ e :=
    (div_le_self hp hc).trans (le_mul_of_one_le_right hp heR)
  calc
    _ ≤ max lower (2 * width R) + 2 * Real.pi / central R :=
      (resonantDialPeriod_bounds (zero_lt_one.trans_le hR) lower).2
    _ ≤ _ := (add_le_add hm hd).trans_eq (by ring)

private theorem dial_fourier_even (g : ℝ → ℝ) (hg : Function.Even g) (R T a : ℝ) :
    (∫ q in -T/2..T/2, (g (q/width R) : ℂ) * cis ((-a)*q)) =
      ∫ q in -T/2..T/2, (g (q/width R) : ℂ) * cis (a*q) := by
  let f (q : ℝ) := (g (q/width R) : ℂ) * cis (a*q)
  have hpoint (q : ℝ) : f (-q) = (g (q/width R) : ℂ) * cis ((-a)*q) := by
    dsimp only [f]
    rw [neg_div, hg, mul_neg, neg_mul]
  have h := intervalIntegral.integral_comp_neg (a := -T/2) (b := T/2) f
  rw [show -(T/2) = -T/2 by ring, show -(-T/2) = T/2 by ring] at h
  simpa only [hpoint, f] using h

private theorem dial_tick_mean_sum {R : ℝ} (ξ : Dial R) :
    (ev ξ.state (tick ξ)).re =
      ∑ j : Fin (dimension R ξ.T), modePrice ξ.T j.val * ‖⟪ket j,ξ.state⟫_ℂ‖ ^ 2 := by
  simp only [ev, tick, sum_apply, inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, diag, mu, ScalarModel.outer,
    InnerProductSpace.rankOne_apply, inner_smul_right]
  change (Complex.ofReal (modePrice ξ.T j.val) *
    (⟪ket j,ξ.state⟫_ℂ * ⟪ξ.state,ket j⟫_ℂ)).re = _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change modePrice ξ.T j.val * RCLike.re (⟪ket j,ξ.state⟫_ℂ * ⟪ξ.state,ket j⟫_ℂ) = _
  rw [inner_mul_symm_re_eq_norm, norm_mul, norm_inner_symm ξ.state (ket j), pow_two]

/-- A canonical dial at a resonant period has its mean tick exactly at
the center because reflection preserves each Fourier coefficient. -/
theorem dial_mean_of_resonant {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 0 < m)
    (ξ : Dial R) (hT : ξ.T = resonantDialPeriod R m) :
    (ev ξ.state (tick ξ)).re = central R := by
  let e : Equiv.Perm (Fin (dimension R ξ.T)) := Fin.revPerm
  have hdim : dimension R ξ.T = 2 * m + 1 := by rw [hT, resonantDialPeriod_dimension hR]
  have hmode (j : Fin (dimension R ξ.T)) :
      modePrice ξ.T (e j).val = 2 * central R - modePrice ξ.T j.val := by
    have hval : (e j).val + j.val = 2 * m := by
      change dimension R ξ.T - (j.val + 1) + j.val = 2 * m
      have hj := j.isLt
      omega
    have hc := resonantDialPeriod_middle_price hR hm
    rw [← hT] at hc
    have hv : ((e j).val : ℝ) + (j.val : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hval
    simp only [modePrice] at hc ⊢
    linear_combination
      (2 * Real.pi / ξ.T) * hv + 2 * hc
  obtain ⟨hnorm, k, _, hcoef⟩ := ξ.initial
  have hs (j : Fin (dimension R ξ.T)) : ⟪ket (e j),ξ.state⟫_ℂ = ⟪ket j,ξ.state⟫_ℂ := by
    rw [hcoef, hcoef, hmode, show central R - (2 * central R - modePrice ξ.T j.val) =
      -(central R - modePrice ξ.T j.val) by ring,
      dial_fourier_even ξ.bump ξ.shape.2.1 R ξ.T]
  let g (j : Fin (dimension R ξ.T)) := ‖⟪ket j,ξ.state⟫_ℂ‖ ^ 2
  let p (j : Fin (dimension R ξ.T)) := modePrice ξ.T j.val
  have hsum : (∑ j, g j) = 1 := by
    change (∑ j, ‖⟪EuclideanSpace.basisFun _ ℂ j,ξ.state⟫_ℂ‖ ^ 2) = 1
    rw [OrthonormalBasis.sum_sq_norm_inner_right, hnorm, one_pow]
  have hrefl := Equiv.sum_comp e (fun j => p j * g j)
  have hsym (j : Fin (dimension R ξ.T)) : p (e j) * g (e j) =
      (2 * central R - p j) * g j := by dsimp only [p, g]; rw [hmode, hs]
  simp only [hsym, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one] at hrefl
  rw [dial_tick_mean_sum]
  change (∑ j, p j * g j) = _
  linarith

theorem resonantDial_mean {R : ℝ} (hR : 0 < R) (lower : ℝ) :
    let ξ := resonantDial R lower hR
    (ev ξ.state (tick ξ)).re = central R :=
  dial_mean_of_resonant hR (resonantDialMode_pos R lower) _ rfl


end QG.Scalar.Records
