import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import QG.Boson.LabelBounds
import QG.Scalar.Fields.Operators.Frequency
import QG.Scalar.Geometry.Dirichlet.Agreement
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! The zeroth infrared label norm and weighted energy control the higher
label norms by splitting the multiplier at unit frequency. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open QG.Scalar.Geometry (xNorm_add_le xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency

set_option autoImplicit false

private theorem infrared_label_weight_le (c : Constants) (m : ℕ) (k : Space3) :
    labelWeight m k ≤ (2 : ℝ)^m * labelWeight 0 k +
      ((2 : ℝ)^(m + 1) / Real.sqrt c.hbar) * bracket k ^ m *
        Real.sqrt (c.hbar * ‖k‖) := by
  have hBracket : 0 ≤ bracket k := Real.sqrt_nonneg _
  by_cases hk : ‖k‖ ≤ 1
  · have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖k‖)
      (by linarith only [hk] : 1 + ‖k‖ ≤ 2) m
    have hLo : labelWeight m k ≤ (2 : ℝ)^m * labelWeight 0 k := by
      simpa only [labelWeight, pow_zero, one_mul] using
        mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1 + ‖k‖ ^ (-3 / 4 : ℝ))
    exact hLo.trans (le_add_of_nonneg_right (by positivity [c.quantum]))
  · have hk₁ : 1 ≤ ‖k‖ := le_of_not_ge hk
    have hRad : ‖k‖ ≤ bracket k :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
    have hBr : 1 + ‖k‖ ≤ 2 * bracket k := by linarith only [hRad, hk₁.trans hRad]
    have hIR : ‖k‖ ^ (-3 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk₁ (by norm_num)
    have hRatio : 1 ≤ Real.sqrt (c.hbar * ‖k‖) / Real.sqrt c.hbar :=
      (le_div_iff₀ (Real.sqrt_pos_of_pos c.quantum)).mpr (by
        rw [one_mul]
        exact Real.sqrt_le_sqrt (le_mul_of_one_le_right c.quantum.le hk₁))
    have hHi : labelWeight m k ≤ ((2 : ℝ)^(m + 1) / Real.sqrt c.hbar) *
        bracket k ^ m * Real.sqrt (c.hbar * ‖k‖) := by
      calc
        labelWeight m k ≤ (2 * bracket k)^m * 2 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hBr m) (by linarith only [hIR])
            (by positivity) (by positivity)
        _ = (2 : ℝ)^(m + 1) * bracket k ^ m := by rw [mul_pow, pow_succ]; ring
        _ ≤ ((2 : ℝ)^(m + 1) * bracket k ^ m) *
            (Real.sqrt (c.hbar * ‖k‖) / Real.sqrt c.hbar) :=
          le_mul_of_one_le_right (by positivity) hRatio
        _ = _ := by ring
    exact hHi.trans (le_add_of_nonneg_left (by unfold labelWeight; positivity))

/-- Below unit frequency the zeroth label weight controls order `m`.
Above unit frequency the order-`m` energy weight controls it. -/
theorem newton_label_norm_le_of_energy (c : Constants) (m : ℕ) {f : Amp}
    (h₀ : Amplitude (weightAmp (labelWeight 0) f))
    (hm : Amplitude (weightAmp (labelWeight m) f)) (he : X m (toEnergy c f)) :
    normAmp (weightAmp (labelWeight m) f) ≤
      (2 : ℝ)^m * normAmp (weightAmp (labelWeight 0) f) +
        ((2 : ℝ)^(m + 1) / Real.sqrt c.hbar) * xNorm m (toEnergy c f) := by
  let P := (2 : ℝ)^m
  let Q := (2 : ℝ)^(m + 1) / Real.sqrt c.hbar
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let u : Amp := (P : ℂ) • weightAmp (labelWeight 0) f
  let v : Amp := (Q : ℂ) • xWeight m (toEnergy c f)
  have hu : Amplitude u := amplitude_smul _ h₀
  have hv : Amplitude v := amplitude_smul _ he
  have hUV := amplitude_add hu hv
  have hDom (k : Space3) (i : Component) :
      ‖weightAmp (labelWeight m) f k i‖ ≤ ‖(u + v) k i‖ := by
    let w := P * labelWeight 0 k + Q * bracket k ^ m * Real.sqrt (c.hbar * ‖k‖)
    have hBracket : 0 ≤ bracket k := Real.sqrt_nonneg _
    have hw : 0 ≤ w := by dsimp [w]; unfold labelWeight; positivity
    have hp : 0 ≤ labelWeight m k := by unfold labelWeight; positivity
    have hEq : (u + v) k i = (w : ℂ) * f k i := by
      simp only [u, v, w, Pi.add_apply, Pi.smul_apply, weightAmp, xWeight, toEnergy,
        weightedAmp, Complex.real_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_pow]
      ring
    rw [hEq]
    change ‖(labelWeight m k : ℂ) * f k i‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hp, Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right (infrared_label_weight_le c m k) (norm_nonneg _)
  refine (normAmp_le_of_component_le hm hUV hDom).trans ?_
  rw [← ampLp_norm hUV, ampLp_add hu hv]
  refine (norm_add_le _ _).trans_eq ?_
  dsimp only [u, v]
  rw [ampLp_smul _ h₀, ampLp_smul _ he, norm_smul, norm_smul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hP, Real.norm_of_nonneg hQ, ampLp_norm h₀,
    ampLp_norm he]
  rfl

/-- Convergent order-two energies and the stated infrared allowance give
the order-two label allowance for all sufficiently large scales. -/
theorem newton_infrared_label (c : Constants) {target : Amp} (ht : X 2 target)
    (f : ℝ → Amp)
    (hf : ∀ᶠ L : ℝ in atTop, Amplitude (f L) ∧
      (∀ j, Amplitude (weightAmp (labelWeight j) (f L))) ∧ X 2 (toEnergy c (f L)))
    (hlim : Tendsto (fun L => xNorm 2 (toEnergy c (f L) - target)) atTop (𝓝 0))
    (hir : ∀ᶠ L : ℝ in atTop, normAmp (weightAmp (labelWeight 0) (f L)) ≤ L^(1/2048 : ℝ)) :
    ∀ᶠ L : ℝ in atTop, normAmp (weightAmp (labelWeight 2) (f L)) ≤ L^(1/1024 : ℝ) := by
  let B := xNorm 2 target + 1
  let D := (8 / Real.sqrt c.hbar) * B
  have hD : 0 ≤ D := by dsimp [D, B]; positivity [xNorm_nonneg 2 target]
  have hFactor : 0 ≤ 8 / Real.sqrt c.hbar := by positivity
  have hGrow := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2048)
  filter_upwards [hf, hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1), hir,
    eventually_ge_atTop (1 : ℝ), hGrow.eventually_ge_atTop (4 + D)]
    with L hF hNear hIR hL hLarge
  have hSize : xNorm 2 (toEnergy c (f L)) ≤ B := by
    have hTriangle := xNorm_add_le (x_sub hF.2.2 ht) ht
    rw [sub_add_cancel] at hTriangle
    exact hTriangle.trans (by dsimp only [B]; linarith only [hNear])
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hPower : 1 ≤ L^(1/2048 : ℝ) := Real.one_le_rpow hL (by norm_num)
  calc
    _ ≤ 4 * normAmp (weightAmp (labelWeight 0) (f L)) +
        (8 / Real.sqrt c.hbar) * xNorm 2 (toEnergy c (f L)) := by
      simpa only [show (2 : ℝ)^(2 : ℕ) = 4 by norm_num,
        show (2 : ℝ)^(2 + 1 : ℕ) = 8 by norm_num] using
        newton_label_norm_le_of_energy c 2 (hF.2.1 0) (hF.2.1 2) hF.2.2
    _ ≤ 4 * L^(1/2048 : ℝ) + D :=
      add_le_add (mul_le_mul_of_nonneg_left hIR (by norm_num))
        (mul_le_mul_of_nonneg_left hSize hFactor)
    _ ≤ (4 + D) * L^(1/2048 : ℝ) := by
      rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right hD hPower)
    _ ≤ L^(1/2048 : ℝ) * L^(1/2048 : ℝ) :=
      mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hLpos.le _)
    _ = L^(1/1024 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num

end QG.Scalar.Laboratory
