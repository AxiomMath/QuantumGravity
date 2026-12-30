import QG.Scalar.Fields.Newton.Readings.HighLeading
import QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

/-! Logarithmic prices of the physical scalar readings along a signed
segment. The logarithm enters before the quadratic evolution. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
open private broad_regular_smul from QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadSecondContinuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {L A B : ℕ → ℝ}

theorem high_subpower_const (hL : Tendsto L atTop atTop) (a : ℝ) :
    subpower atTop L (fun _ => a) 0 := by
  intro ξ hξ
  simpa only [Function.comp_apply, zero_add] using
    ((tendsto_rpow_atTop hξ).comp hL).eventually_ge_atTop |a|

theorem high_subpower_mono (h : subpower atTop L B 0)
    (hAB : ∀ᶠ n in atTop, |A n| ≤ B n) : subpower atTop L A 0 := by
  intro ξ hξ
  filter_upwards [hAB,h ξ hξ] with n ha hb
  exact ha.trans ((le_abs_self _).trans hb)

theorem high_subpower_add (hL : Tendsto L atTop atTop)
    (ha : subpower atTop L A 0) (hb : subpower atTop L B 0) :
    subpower atTop L (fun n => A n + B n) 0 :=
  high_subpower_mono (subpower_zero_add hL ha hb) (.of_forall fun _ => abs_add_le _ _)

theorem high_subpower_abs (h : subpower atTop L A 0) :
    subpower atTop L (fun n => |A n|) 0 := by
  simpa only [subpower, abs_abs] using h

theorem high_subpower_log (hL : Tendsto L atTop atTop)
    (ha : subpower atTop (Real.log ∘ L) A 0) : subpower atTop L A 0 := by
  intro ξ hξ
  rw [zero_add]
  exact high_log_price hL (high_subpower_abs ha) hξ

/-- A continuous scalar along the chosen paths with one slow
bound for all dates, before taking the graph orders. -/
structure HighScalar (I : Set ℝ) (L : ℕ → ℝ) (a : ℕ → ℝ → ℝ) : Prop where
  bound : ∃ C : ℕ → ℝ, subpower atTop (Real.log ∘ L) C 0 ∧
    ∀ᶠ n in atTop, ∀ s ∈ I, |a n s| ≤ C n
  continuous : ∀ᶠ n in atTop, ContinuousOn (a n) I

variable {I : Set ℝ} {a b : ℕ → ℝ → ℝ}

namespace HighScalar

theorem constant (ha : subpower atTop (Real.log ∘ L) A 0) :
    HighScalar I L (fun n _ => A n) :=
  ⟨⟨_,high_subpower_abs ha,.of_forall fun _ _ _ => le_rfl⟩,
    .of_forall fun _ => continuousOn_const⟩

theorem add (ha : HighScalar I L a) (hb : HighScalar I L b) (hL : Tendsto L atTop atTop) :
    HighScalar I L (fun n s => a n s + b n s) := by
  obtain ⟨C,hC,h₁⟩ := ha.bound
  obtain ⟨D,hD,h₂⟩ := hb.bound
  refine ⟨⟨_,high_subpower_add (Real.tendsto_log_atTop.comp hL) hC hD,?_⟩,
    (ha.continuous.and hb.continuous).mono fun _ h => h.1.add h.2⟩
  filter_upwards [h₁,h₂] with n hc hd
  exact fun s hs => (abs_add_le _ _).trans (add_le_add (hc s hs) (hd s hs))

theorem mul (ha : HighScalar I L a) (hb : HighScalar I L b) (hL : Tendsto L atTop atTop) :
    HighScalar I L (fun n s => a n s * b n s) := by
  obtain ⟨C,hC,h₁⟩ := ha.bound
  obtain ⟨D,hD,h₂⟩ := hb.bound
  refine ⟨⟨_,closing_pair_subpower_mul (Real.tendsto_log_atTop.comp hL) hC hD,?_⟩,
    (ha.continuous.and hb.continuous).mono fun _ h => h.1.mul h.2⟩
  filter_upwards [h₁,h₂] with n hc hd
  intro s hs
  rw [abs_mul]
  exact mul_le_mul (hc s hs) (hd s hs) (abs_nonneg _) ((abs_nonneg _).trans (hc s hs))

theorem square (ha : HighScalar I L a) (hL : Tendsto L atTop atTop) :
    HighScalar I L (fun n s => a n s ^ 2) := by
  simpa only [pow_two] using ha.mul ha hL

theorem price (ha : HighScalar I L a) (hL : Tendsto L atTop atTop) :
    ∀ ξ > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ I, |a n s| ≤ (L n)^ξ := by
  obtain ⟨C,hC,h₁⟩ := ha.bound
  intro ξ hξ
  filter_upwards [h₁,high_log_price hL hC hξ] with n hc hp
  exact fun s hs => (hc s hs).trans hp

theorem regular {H : Hilbert} {G : Spectrum H} {k : ℕ}
    {T : ℕ → ℝ → Module.End ℂ (movingEnergyCore G)}
    (ha : HighScalar I L a) (hI : IsCompact I)
    (h : ∀ᶠ n in atTop, BroadRegular G I k (T n)) :
    ∀ᶠ n in atTop, BroadRegular G I k (fun s => (a n s:ℂ) • T n s) := by
  filter_upwards [ha.continuous,h] with n hc ht
  exact broad_regular_smul hI (Complex.continuous_ofReal.comp_continuousOn hc) ht

end HighScalar

theorem HighExpansion.value {c : Constants} {y : ℕ → ℝ → Amp}
    {T : ℕ → Op completedHilbert} {t : ℕ → Amp → ℝ}
    {P Q : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}
    (h : HighExpansion c I L y T t P Q) :
    HighScalar I L (fun n s => t n (toAmp c (y n s))) := ⟨h.scalar,h.continuous⟩

end QG.Scalar.Fields
