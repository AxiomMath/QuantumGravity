import QG.Scalar.Dynamics.Radiation.Shares.BroadShareExpansion
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareError

/-! The scaled higher-clock increment is a quadratic coefficient,
and its first-order price preserves the entry hypotheses. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein
open Canonical.RadialDelay (Windows)

set_option autoImplicit false

/-- Normalize the increment by the squared signal. On its eventual
nonzero range this normalization leaves zero quadratic remainder. -/
theorem broad_high_increment {c : Constants} {W : Windows} {δ a : ℝ}
    {L b : ℕ → ℝ} {x g : ℕ → Amp} (hs : SmallSignal L b)
    (hx : MiddleInput (fun n => broadShareCost W δ a L b n * (b n)^2) x)
    (hg : BroadCoefficientError c (fun n => toEnergy c (((b n)^2)⁻¹ • x n - g n))) :
    ∃ q : ℕ → Amp, MiddleInput (broadShareCost W δ a L b) q ∧
      BroadSmall b (fun n => x n - (b n)^2 • q n) ∧
      BroadCoefficientError c (fun n => toEnergy c (q n - g n)) := by
  let G := broadShareCost W δ a L b
  let t (n : ℕ) : ℝ := ((b n)^2)⁻¹
  let q (n : ℕ) := t n • x n
  have hb : ∀ᶠ n in atTop, b n ≠ 0 := hs.2.eventually self_mem_nhdsWithin
  have hq : MiddleInput G q := by
    apply broad_input_mono (broad_input_smul hx t)
    filter_upwards [hb] with n hn
    change |((b n)^2)⁻¹| * (G n * (b n)^2) ≤ G n
    rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), mul_comm (G n) ((b n)^2),
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hn), one_mul]
  have hScaled : MiddleInput (fun n => G n * (b n)^2) (fun n => (b n)^2 • q n) := by
    apply broad_input_mono (broad_input_smul hq (fun n => (b n)^2))
    exact Eventually.of_forall fun n => by rw [abs_of_nonneg (sq_nonneg _), mul_comm]
  have hDiff := broad_input_sub hx hScaled
  refine ⟨q, hq, ⟨hDiff.valid, hDiff.weighted, ?_⟩, hg⟩
  intro m ε hε
  filter_upwards [hb, (BroadSmall.zero b).small m ε hε] with n hn hZero
  have hCancel : x n - (b n)^2 • q n = 0 := by
    dsimp only [q, t]
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hn), one_smul, sub_self]
  rw [hCancel]
  simpa only [Pi.zero_apply] using hZero

/-- An increment of the priced quadratic size preserves the entry
amplitude bounds after the signed free flight. -/
theorem broad_high_entry {c : Constants} {W : Windows} {δ a : ℝ} {L b : ℕ → ℝ}
    {x y : ℕ → Amp} {T : ℝ} (hs : SmallSignal L b) (hδ : 0 < δ) (ha : 0 < a)
    (hx : BroadEntry c L b x) (hy : OpeningIntervals c L y)
    (hStep : MiddleInput (fun n => broadShareCost W δ a L b n * (b n)^2)
      (fun n => y n - freeFlight T (x n))) : BroadEntry c L b y := by
  let G := broadShareCost W δ a L b
  have hRate := broad_share_rate (W := W) hδ ha hs
  have hInput : MiddleInput (fun n => |b n|) (fun n => y n - freeFlight T (x n)) := by
    apply broad_input_mono hStep
    filter_upwards [hRate.eventually_le_const zero_lt_one] with n hn
    have hG : 1 ≤ G n := broad_share_cost W δ a L b n
    have hG₂ : G n ≤ (G n)^2 := by
      rw [pow_two]
      exact le_mul_of_one_le_left (zero_le_one.trans hG) hG
    have hLe : G n * |b n| ≤ 1 :=
      (mul_le_mul_of_nonneg_right hG₂ (abs_nonneg _)).trans hn
    change G n * (b n)^2 ≤ |b n|
    rw [← sq_abs (b n), pow_two, ← mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hLe (abs_nonneg (b n))
  refine ⟨?_, hy⟩
  simpa only [sub_add_cancel] using broad_input_add hInput (hx.flight T).input

end QG.Scalar.Dynamics.Radiation
