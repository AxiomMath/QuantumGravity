import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitBands
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReadyContact

/-! The physical terminal gap holds on every live key of a fixed
design stage, including the exact integer fit and finite port widths. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology

namespace QG.Scalar.Microscopic.StationaryExterior

open private terminalSize_half from QG.Scalar.BlackHoles.Microscopic.Partners.TerminalFit

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- At fixed design bounds the terminal frequency is uniformly
bounded away from the original main and low frequencies. The
terminal size is the full rounded count used by both exit tests. -/
theorem eventually_exitBandGap_uniform (Cmax Amax Hmax : ℝ) (hC : 1 ≤ Cmax)
    (hA : 0 ≤ Amax) :
    ∀ᶠ j : ℕ in atTop, ∀ {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
        (B : QG.Canonical.BH.System w f J F), ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      ∀ d : Mesh l.val, d.C ≤ Cmax → d.A ≤ Amax → d.high ≤ Hmax →
        max (d.high / l.val.2.1 + spacing l.val/2)
            ((1/5)/(d.C * Real.sqrt (length₂ l.val)) + spacing l.val) <
          (2/5 : ℝ) * ((0.9 * d.C * Real.sqrt (length₂ l.val)) / (terminalSize d / 2 : ℕ) -
            spacing l.val) - spacing l.val/2 := by
  let K := 1 + Amax * Cmax^2 / 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hR.eventually_ge_atTop (3 * Real.exp (max 1 (20 * K))),
    hR.eventually_ge_atTop (3 * (20 * Hmax * K)),
    hR.eventually_ge_atTop (3 * (40 * Real.pi * K))]
    with j hlog hhigh hspace w f J F B l hl d hCd hAd hHd
  let s := l.val
  let M := s.2.1
  let t := Real.log M
  let n := terminalSize d / 2
  have hLive : (0.45 : ℝ) * r j ≤ M := by simpa only [hl] using l.property.2.1.1
  have hr₀ : 0 ≤ r j := by unfold r; positivity
  have hlower : r j / 3 ≤ M := by linarith only [hLive, hr₀]
  have hExp : Real.exp (max 1 (20 * K)) ≤ M := by linarith only [hlower, hlog]
  have hM : 0 < M := (Real.exp_pos _).trans_le hExp
  have ht : max 1 (20 * K) ≤ t := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hExp
  have ht₁ : 1 ≤ t := (le_max_left _ _).trans ht
  have ht₂ : 20 * K ≤ t := (le_max_right _ _).trans ht
  have hSqrt : Real.sqrt (length₂ s) = t := Real.sqrt_sq (by linarith only [ht₁])
  have hD_C : 1 < d.C := d.allowed.2.2.2.2.2.2.1
  have hD_A : 0 ≤ d.A := by linarith only [d.allowed.2.2.2.2.2.2.2.1, Real.pi_pos]
  have hD_A_pos : 0 < d.A := by linarith only [d.allowed.2.2.2.2.2.2.2.1, Real.pi_pos]
  have hfit : d.A * d.C^2 / 2 ≤ Amax * Cmax^2 / 2 := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul hAd (pow_le_pow_left₀ (by linarith only [hD_C]) hCd _) (sq_nonneg _) hA)
      (by norm_num)
  have hn₀ : 0 < (n : ℝ) := by
    rw [show n = ⌈d.A * d.C ^ 2 * t / 2⌉₊ from terminalSize_half d]
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  have hn : (n : ℝ) ≤ K * t := calc
    _ ≤ d.A * d.C^2 * t / 2 + 1 := by
      rw [show n = ⌈d.A * d.C ^ 2 * t / 2⌉₊ from terminalSize_half d]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    _ = (d.A * d.C^2 / 2) * t + 1 := by ring
    _ ≤ (Amax * Cmax^2 / 2) * t + t :=
      add_le_add (mul_le_mul_of_nonneg_right hfit (by linarith only [ht₁])) ht₁
    _ = K * t := by dsimp [K]; ring
  have hterm : (0.9 : ℝ) / K ≤ (0.9 * d.C * t) / (n : ℝ) := by
    apply (le_div_iff₀ hn₀).mpr
    calc
      _ ≤ (0.9 : ℝ) / K * (K * t) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = (0.9 : ℝ) * t := by field_simp
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (by linarith only [hD_C]) (by linarith only [ht₁])
  have hbin : d.high / M ≤ 1 / (20 * K) := by
    have hlarge : 20 * Hmax * K ≤ M := by linarith only [hlower, hhigh]
    have hp := mul_le_mul_of_nonneg_left hHd (show 0 ≤ 20 * K by positivity)
    rw [div_le_div_iff₀ hM (by positivity : 0 < 20 * K)]
    nlinarith only [hp, hlarge]
  have hlow : (1/5 : ℝ) / (d.C * t) ≤ 1 / (20 * K) := by
    have hct : 20 * K ≤ d.C * t :=
      ht₂.trans (le_mul_of_one_le_left (by linarith only [ht₁]) hD_C.le)
    rw [div_le_div_iff₀ (by positivity : 0 < d.C * t) (by positivity : 0 < 20 * K)]
    linarith only [hct, hK]
  have hsp : spacing s ≤ 1 / (20 * K) := by
    have hlarge : 40 * Real.pi * K ≤ M := by linarith only [hlower, hspace]
    have hsq : 1 ≤ t^2 := by
      nlinarith only [ht₁, mul_nonneg (show 0 ≤ t - 1 by linarith only [ht₁])
        (show 0 ≤ t + 1 by linarith only [ht₁])]
    have hML : M ≤ M * t^2 := le_mul_of_one_le_right hM.le hsq
    change 2 * Real.pi / (M * t^2) ≤ _
    rw [div_le_div_iff₀ (by positivity : 0 < M * t^2) (by positivity : 0 < 20 * K)]
    nlinarith only [hlarge, hML]
  change max (d.high / M + spacing s/2) ((1/5)/(d.C * Real.sqrt (length₂ s)) + spacing s) <
    (2/5 : ℝ) * ((0.9 * d.C * Real.sqrt (length₂ s)) / (n : ℝ) - spacing s) - spacing s / 2
  rw [hSqrt, max_lt_iff]
  have hKinv : 0 < K⁻¹ := inv_pos.mpr hK
  rw [show (0.9 : ℝ) / K = 0.9 * K⁻¹ by ring] at hterm
  have he : 1 / (20 * K) = (1/20 : ℝ) * K⁻¹ := by field_simp
  rw [he] at hbin hlow hsp
  constructor <;> linarith only [hterm, hbin, hlow, hsp, hKinv]

/-- Physical terminal band gap on a given system. -/
theorem eventually_exitBandGap (Cmax Amax Hmax : ℝ) (hC : 1 ≤ Cmax)
    (hA : 0 ≤ Amax) :
    ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      ∀ d : Mesh l.val, d.C ≤ Cmax → d.A ≤ Amax → d.high ≤ Hmax →
        max (d.high / l.val.2.1 + spacing l.val/2)
            ((1/5)/(d.C * Real.sqrt (length₂ l.val)) + spacing l.val) <
          (2/5 : ℝ) * ((0.9 * d.C * Real.sqrt (length₂ l.val)) / (terminalSize d / 2 : ℕ) -
            spacing l.val) - spacing l.val/2 :=
  (eventually_exitBandGap_uniform (x := x) Cmax Amax Hmax hC hA).mono fun _ h => h B

end QG.Scalar.Microscopic.StationaryExterior
