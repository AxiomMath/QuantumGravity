import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadHighIncrement

/-! Price a response increment after dividing by the squared signal. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Canonical.RadialDelay (Windows)

set_option autoImplicit false

/-- The normalized increment has the quadratic price, with an eventually
zero remainder on the original sequence. -/
theorem response_increment_price {W : Windows} {δ a : ℝ} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hs : SmallSignal L b)
    (hx : MiddleInput (fun n => broadShareCost W δ a L b n * (b n)^2) x) :
    let q := fun n => ((b n)^2)⁻¹ • x n
    MiddleInput (broadShareCost W δ a L b) q ∧ BroadSmall b (fun n => x n - (b n)^2 • q n) := by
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
  refine ⟨hq, ⟨hDiff.valid, hDiff.weighted, ?_⟩⟩
  intro m ε hε
  filter_upwards [hb, (BroadSmall.zero b).small m ε hε] with n hn hZero
  have hCancel : x n - (b n)^2 • q n = 0 := by
    dsimp only [q, t]
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hn), one_smul, sub_self]
  rw [hCancel]
  simpa only [Pi.zero_apply] using hZero

end QG.Scalar.Fields
