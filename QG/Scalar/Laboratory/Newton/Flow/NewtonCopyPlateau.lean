import QG.Scalar.Laboratory.Newton.Flow.NewtonOrderedPlateau
import QG.Scalar.Fields.Newton.Activation.NewtonGramSoft

/-! On the two strict ordered plateaux only the saturated mass and
the two original removal Grams survive in each copy. -/

noncomputable section

open Filter
open scoped Polynomial Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering Canonical.CellRegion
open private trialOrderedBiasCorrection trialOrderedGuard trialOrderedHeight
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option maxRecDepth 4096

/-- Physical energy of a copy after cancellation of its signed bias. -/
def newtonPlateauCopy (c : Constants) (a : ℝ) (j : ℕ) (p : ℝ[X]) (w : ℝ × ℝ × ℝ) : ℝ :=
  c.mass⁻¹ ^ 2 * (p.eval w.1 - trialOrderedGuard a j * w.2.1 - w.2.2)

/-- The polynomial can be arbitrary. The exact cancellation occurs
before any approximation of the saturation by the identity. -/
theorem newton_copy_plateau (c : Constants) {a : ℝ} (ha : 0 < a) {j : ℕ} (hj : 3 ≤ j)
    (b : ℝ) (p H : ℝ[X]) {z : ℝ × ℝ × ℝ}
    (hReserve : a / 4 < z.2.2) (hDefect : a ^ 2 / 8 < z.1 ^ 2 - z.2.1 ^ 2)
    (w : ℝ × ℝ × ℝ) :
    newtonOrderedCopyValue c a j b p H z w = newtonPlateauCopy c a j p w := by
  have h₃ : (3:ℝ) ≤ j := by exact_mod_cast hj
  have hx : 3 * Real.exp (-(j:ℝ)) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith only [h₃,Real.add_one_le_exp (j:ℝ)]
  have hd := (sub_pos.mpr hx).ne'
  obtain ⟨hs,hc,ht⟩ := newton_ordered_plateau_symbols ha hReserve hDefect
  have gate (t m : ℝ) : newtonGateValue a t H z m = 1 := by
    simp only [newtonGateValue,hs,hc,zero_mul,add_zero,one_pow]
  unfold newtonOrderedCopyValue newtonBiasedCopyValue newtonPlateauCopy
  simp only [gate,ht,newtonCopyValue,sub_self,zero_pow (by decide : 2 ≠ 0),
    zero_mul,mul_zero,sub_zero,one_pow,one_mul,trialOrderedBiasCorrection]
  field_simp
  ring

variable {c : Constants} {x : Realized c} {F : Profiles} {a b₀ C₀ b ℓ : ℝ} {j : ℕ}
    {ha : 0 < a} {hj : 3 ≤ j} {hb : 0 < b} {hbj : b ≤ (j:ℝ)^18}
    {hℓ : 0 < ℓ} {ps : List TrialRealTaylorTerm}
    (W : TrialOrderedGramStageData x F ha C₀ b₀ (c.mass/4800) hj hb hbj hℓ ps)

/-- Both physical copies, with the signed coefficient of the second edge. -/
def newtonPlateauMiddle (c : Constants) (a : ℝ) (j : ℕ) (p : ℝ[X])
    (w : ℝ → ℝ × ℝ × ℝ) : ℝ :=
  let t q := newtonPlateauCopy c a j p (w q)
  t 1 + (1/7:ℝ) * (t 1 - t 2)

theorem newton_gram_plateau (f : Amp) (L r : ℝ)
    (h : ∀ q : ℝ, q = 1 ∨ q = 2 →
      let z := newtonOrderedCenter c F j q r (trialOrderedHeight b) f L
      a / 4 < z.2.2 ∧ a ^ 2 / 8 < z.1 ^ 2 - z.2.1 ^ 2)
    (w : ℝ → ℝ × ℝ × ℝ) :
    newtonGramSoftValue W f L r w = newtonPlateauMiddle c a j W.saturation w := by
  obtain ⟨h₁,h₁'⟩ := h 1 (.inl rfl)
  obtain ⟨h₂,h₂'⟩ := h 2 (.inr rfl)
  simp only [newtonGramSoftValue,newtonPlateauMiddle,
    newton_copy_plateau c ha hj b W.saturation W.slack h₁ h₁',
    newton_copy_plateau c ha hj b W.saturation W.slack h₂ h₂',
    (newton_ordered_plateau_symbols ha h₁ h₁').1,one_pow,mul_one]

/-- At all sufficiently late stages both strict tests hold simultaneously,
including the actual logarithmic subtraction height. -/
theorem newton_both_plateaux (c : Constants) (F : Profiles) {a : ℝ} (ha : 0 < a)
    {j : ℕ → ℕ} {b L r : ℕ → ℝ} {s : ℝ} (hj : Tendsto j atTop atTop)
    (hb : Tendsto b atTop atTop) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hs : 0 < s) (hRatio : Tendsto (fun n => L n / r n) atTop (𝓝 s))
    {f : ℕ → Amp} {y : Amp} (hE : ∀ n, Amplitude (toEnergy c (f n))) (hy : Amplitude y)
    (hY : Tendsto (fun n => normAmp (toEnergy c (f n) - y)) atTop (𝓝 0))
    (hMass : (5/8 : ℝ) * (c.mass*a) ≤ s * normAmp y ^ 2)
    (hFlux : ‖flux y‖ ≤ normAmp y ^ 2 / 4) :
    ∀ᶠ n in atTop, ∀ q : ℝ, q = 1 ∨ q = 2 →
      let z := newtonOrderedCenter c F (j n) q (r n) (trialOrderedHeight (b (j n))) (f n) (L n)
      a / 4 < z.2.2 ∧ a ^ 2 / 8 < z.1 ^ 2 - z.2.1 ^ 2 := by
  have hHeight : Tendsto (fun n => trialOrderedHeight (b (j n))) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _)
      (Real.tendsto_log_atTop.comp (tendsto_atTop_mono
        (fun n => le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)) (hb.comp hj)))
  have test {q : ℝ} (hq : 0 < q) :=
    newton_ordered_plateau c F hj hHeight hL hr hs hq hRatio ha hE hy hY hMass hFlux
  filter_upwards [test zero_lt_one,test (by norm_num : (0:ℝ) < 2)] with n h₁ h₂ q hq
  rcases hq with rfl | rfl
  · exact h₁
  · exact h₂

end QG.Scalar.Laboratory
