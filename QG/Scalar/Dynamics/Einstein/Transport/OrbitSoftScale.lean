import QG.Scalar.Dynamics.Einstein.Rotations.RotationScale

/-! A common soft strength retaining the stage-weighted decay. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Radiation

set_option autoImplicit false

/-- If every fixed weighted norm vanishes at the stage rate, one positive
strength supports all the entry bounds and vanishes at the same rate. -/
theorem orbit_soft_scale {c : Constants} (W : Canonical.RadialDelay.Windows)
    {L : ℕ → ℝ} {x : ℕ → Amp} (hL : Tendsto L atTop atTop) (hx : ∀ n, Amplitude (x n))
    (hw : ∀ n m, Amplitude (weightAmp (labelWeight m) (x n)))
    (h : ∀ m, Tendsto (fun n => normAmp (weightAmp (labelWeight m) (x n)) ^ 2 *
      (1 + (W.stage (L n ^ 5) : ℝ))) atTop (𝓝 0))
    (hI : OpeningIntervals c L x) :
    ∃ b : ℕ → ℝ, SmallSignal L b ∧
      Tendsto (fun n => b n ^ 2 * (1 + (W.stage (L n ^ 5) : ℝ))) atTop (𝓝 0) ∧
      BroadEntry c L b x := by
  classical
  let A (n : ℕ) : ℝ := 1 + (W.stage (L n ^ 5) : ℝ)
  have hOne (n : ℕ) : 1 ≤ A n := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hA (n : ℕ) : 0 < A n := zero_lt_one.trans_le (hOne n)
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp only [ε]; positivity
  let ready (n k : ℕ) :=
    ∀ m : Fin (k + 1), normAmp (weightAmp (labelWeight m) (x n)) ^ 2 * A n ≤ ε k ^ 2
  have hReady (k : ℕ) : ∀ᶠ n in atTop, ready n k :=
    eventually_all.mpr fun m => (h m).eventually_le_const (sq_pos_of_pos (hε k))
  let k (n : ℕ) := Nat.findGreatest (ready n) n
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop m, hReady m] with n hn hm
    exact Nat.le_findGreatest hn hm
  have hSelected : ∀ᶠ n in atTop, ready n (k n) :=
    (hReady 0).mono fun n hn => Nat.findGreatest_spec (Nat.zero_le n) hn
  have hεLim : Tendsto (fun n => ε (k n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  let b (n : ℕ) := ε (k n) / Real.sqrt (A n)
  have hb (n : ℕ) : 0 < b n := div_pos (hε _) (Real.sqrt_pos.mpr (hA n))
  have hbLim : Tendsto b atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun n => (hb n).le)
      (.of_forall fun n => div_le_self (hε _).le (Real.one_le_sqrt.mpr (hOne n))) hεLim
  have hStage (n : ℕ) : b n ^ 2 * A n = ε (k n) ^ 2 := by
    dsimp only [b]
    rw [div_pow, Real.sq_sqrt (hA n).le, div_mul_cancel₀ _ (hA n).ne']
  have hStageLim : Tendsto (fun n => b n ^ 2 * A n) atTop (𝓝 0) := by
    rw [show (fun n => b n ^ 2 * A n) = (fun n => ε (k n) ^ 2) from funext hStage]
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hεLim.pow 2
  refine ⟨b, ⟨hL, tendsto_nhdsWithin_iff.mpr ⟨hbLim, .of_forall fun n => (hb n).ne'⟩⟩,
    hStageLim, ⟨⟨hx, hw, ?_⟩, hI⟩⟩
  intro m
  refine ⟨1, zero_le_one, ?_⟩
  filter_upwards [hSelected, hk.eventually_ge_atTop m] with n hSelected hn
  have hPrice := hSelected ⟨m, Nat.lt_succ_of_le hn⟩
  change normAmp (weightAmp (labelWeight m) (x n)) ^ 2 * A n ≤ ε (k n) ^ 2 at hPrice
  rw [← hStage n] at hPrice
  have hSquare := le_of_mul_le_mul_right hPrice (hA n)
  simpa only [one_mul, abs_of_pos (hb n)] using le_of_sq_le_sq hSquare (hb n).le

end QG.Scalar.Dynamics.Einstein
