import QG.Scalar.Fields.Newton.Activation.HighJetBasic
import QG.Scalar.Fields.Newton.Activation.HighPolynomialStage

/-! Regular centred powers on the joint core at every fixed Taylor order. -/

noncomputable section

open Filter Set
open scoped Polynomial

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open private broad_regular_smul from QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadSecondContinuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


variable {H : Hilbert} {G : Spectrum H} {I : Set ℝ}
local notation "EndG" => Module.End ℂ (movingEnergyCore G)

private theorem high_regular_pow (hG : G.nonnegative) {m : ℕ} {A : ℝ → EndG}
    (h : BroadRegular G I m A) (j : ℕ) :
    BroadRegular G I (j*m) (fun s => (A s)^j) := by
  induction j with
  | zero => simpa only [zero_mul,pow_zero] using (high_regular_one (G := G) (I := I))
  | succ j ih =>
    simpa only [Nat.succ_mul,pow_succ] using high_regular_mul hG ih h

/-- The loss is fixed after the Taylor degree and the loss of the input
have been chosen. Only the existence of this order is used in the flow. -/
theorem high_regular_taylor (hG : G.nonnegative) (hI : IsCompact I)
    {m : ℕ} {P : ℝ → EndG} (hP : BroadRegular G I m P)
    {x : ℝ → ℝ} (hx : ContinuousOn x I) (p : ℝ[X]) (k : ℕ) :
    ∃ b, BroadRegular G I b (fun s => ∑ j ∈ Finset.range k,
      (highPolynomialCoefficient p (x s) j:ℂ) • (P s - (x s:ℂ) • 1)^j) := by
  have hCentred : BroadRegular G I (max m 0) (fun s => P s - (x s:ℂ) • 1) := by
    have hOne : BroadRegular G I 0 (fun _ => 1) := high_regular_one
    have hNeg := broad_regular_smul hI (Complex.continuous_ofReal.comp_continuousOn hx).neg hOne
    have he : (fun s => P s - (x s:ℂ) • 1) =
        (fun s => P s + (-(x s:ℂ)) • 1) := by
      funext s
      rw [sub_eq_add_neg]
      exact congrArg (P s + ·) (neg_smul (x s:ℂ) (1 : EndG)).symm
    rw [he]
    exact high_regular_add hG hP hNeg
  induction k with
  | zero =>
    simpa only [Finset.range_zero,Finset.sum_empty] using
      (show ∃ b, BroadRegular G I b (fun _ => 0) from ⟨0,high_regular_zero⟩)
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    have hCont := (highPolynomialCoefficient_continuous p k).comp_continuousOn hx
    have hNext := broad_regular_smul hI (Complex.continuous_ofReal.comp_continuousOn hCont)
      (high_regular_pow hG hCentred k)
    simp only [Finset.sum_range_succ]
    exact ⟨_,high_regular_add hG hb hNext⟩

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core
variable {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    {T U : ℕ → Op completedHilbert} {t u : ℕ → Amp → ℝ}
    {B D W Q : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}

/-- The operator before taking powers is uniformly subpower at all
dates. This bound is needed on the left of the column remainder. -/
theorem HighExpansion.centered_price (h : HighExpansion c I L y T t B D)
    (hL : Tendsto L atTop atTop) :
    ∀ ξ > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ I,
      ‖T n - t n (toAmp c (y n s)) • 1‖ ≤ L n^ξ := by
  obtain ⟨C,hC,hc⟩ := h.scalar
  have hPay := high_subpower_add hL h.op (high_subpower_log hL hC)
  intro ξ hξ
  filter_upwards [hPay ξ hξ,hc] with n hn hVal
  intro s hs
  rw [zero_add] at hn
  refine (norm_sub_le _ _).trans (le_trans (add_le_add le_rfl ?_) ((le_abs_self _).trans hn))
  rw [norm_smul,Real.norm_eq_abs]
  have hOne : ‖(1 : Op completedHilbert)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by intro w; simp)
  exact (mul_le_of_le_one_right (abs_nonneg _) hOne).trans (hVal s hs)

end QG.Scalar.Fields
