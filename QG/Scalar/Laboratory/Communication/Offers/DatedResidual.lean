import QG.Scalar.Laboratory.Communication.Offers.DatedOfferCover
import QG.Scalar.Laboratory.Communication.Offers.MainReadFlags

/-! Sum the two original retained-flag column errors for the dated main read. -/

noncomputable section
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open private columnSum_of_bound from QG.Scalar.Laboratory.Communication.Offers.CoverTransfer
open private datedPilot_opening_budget from QG.Scalar.Laboratory.Communication.Offers.DatedOfferCover

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} {A : OscFrame w ι}
  {n : ℕ} {δ : ℝ}

private theorem two_mul_sqrt_dated_flag_errors_le {β : Type} [Fintype β]
    (hCard : Fintype.card β ≤ 32) (hδ : 0 ≤ δ) (u v : β → Bool → ℕ → x.H.E)
    (hError : ∀ i accept, centreColumnError (u i accept) (v i accept) ≤
      ENNReal.ofReal (clockProjectionBudget n 32 δ)) :
    2 * Real.sqrt (∑ i : β, ∑' m : ℕ,
      (‖u i true m - v i true m‖ ^ 2 + ‖u i false m - v i false m‖ ^ 2)) ≤ δ := by
  let b := clockProjectionBudget n 32 δ
  let R := ∑ i : β, ∑' m : ℕ,
    (‖u i true m - v i true m‖ ^ 2 + ‖u i false m - v i false m‖ ^ 2)
  have hb : 0 ≤ b := clockProjectionBudget_nonneg n 32 δ
  have hBranch (i : β) (accept : Bool) :
      Summable (fun m => ‖u i accept m - v i accept m‖ ^ 2) ∧
        (∑' m, ‖u i accept m - v i accept m‖ ^ 2) ≤ b :=
    columnSum_of_bound (fun _ => sq_nonneg _) hb (hError i accept)
  have hR : R ≤ (Fintype.card β : ℝ) * (b + b) := calc
    R ≤ ∑ _i : β, (b + b) := by
      apply Finset.sum_le_sum
      intro i _
      rw [(hBranch i true).1.tsum_add (hBranch i false).1]
      exact add_le_add (hBranch i true).2 (hBranch i false).2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hDen : 1 ≤ ((n : ℝ) + 1) ^ 8 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hRatio : δ / ((n : ℝ) + 1) ^ 8 ≤ δ := div_le_self hδ hDen
  have hSquare : 4 * R ≤ δ ^ 2 := calc
    _ ≤ 4 * (Fintype.card β : ℝ) * (b + b) := by linarith only [hR]
    _ ≤ (δ / ((n : ℝ) + 1) ^ 8) ^ 2 := datedPilot_opening_budget hCard n δ
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hRatio 2
  have hRoot : Real.sqrt R ≤ δ / 2 :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith only [hSquare]⟩
  linarith only [hRoot]

/-- The per-flag errors on the original waited main stock pay the exact
residual required for `mainOpening_flags_of_read`. -/
theorem mainDatedResidual_sqrt_le_of_centreColumnError (o : Opening A) (s : Program)
    (T : Lab.Letter → Iso x.H x.H) (σ : State x.H) (dt : ℝ) (hδ : 0 ≤ δ)
    (hError : ∀ i (accept : Bool), let f := if accept then none else some i
      centreColumnError (fun m => x.wait (dt * c.length) (branch o i f (o.supply.stock.vec m)))
        (fun m => if accept = s.accept then T (if accept then i else (0, 0)) (σ.vec m) else 0) ≤
          ENNReal.ofReal (clockProjectionBudget n 32 δ)) :
    2 * Real.sqrt (mainDatedResidual o s T σ dt) ≤ δ := by
  let u (i : Lab.Letter) (accept : Bool) (m : ℕ) :=
    x.wait (dt * c.length) (branch o i (if accept then none else some i) (o.supply.stock.vec m))
  let v (i : Lab.Letter) (accept : Bool) (m : ℕ) :=
    if accept = s.accept then T (if accept then i else (0, 0)) (σ.vec m) else 0
  have hCard : Fintype.card Lab.Letter ≤ 32 := by
    norm_num [Lab.Letter, Fintype.card_prod, Fintype.card_fin]
  have h := two_mul_sqrt_dated_flag_errors_le hCard hδ u v hError
  cases hAccept : s.accept <;> simpa [u, v, branch, mainDatedResidual, hAccept] using h

end QG.Scalar.Measurements.Laboratory
