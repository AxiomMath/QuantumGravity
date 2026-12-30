import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourUniform

/-! Uniform bounds on the moving labels and the meeting scale. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Bounds on every cofinal sequence of signed dates yield a uniform bound
at each fixed order over the entire signed interval. -/
theorem BroadColourLabels.uniformBound {c : Constants} {W : Windows} {t : ℝ}
    {L : ℕ → ℝ} {p : ℕ → ℝ → Amp} (h : BroadColourLabels c W L t p) (m : ℕ) :
    ∃ H ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t, xNorm m (p n s) ≤ H := by
  classical
  by_contra hNo
  have hBad (k : ℕ) : ∃ n : ℕ, ∃ s : ℝ, k ≤ n ∧ s ∈ uIcc 0 t ∧ (k : ℝ) < xNorm m (p n s) := by
    have hFail : ¬ ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t, xNorm m (p n s) ≤ (k : ℝ) :=
      fun hn => hNo ⟨k, Nat.cast_nonneg _, hn⟩
    obtain ⟨n, hn, hnBad⟩ := frequently_atTop.mp (not_eventually.mp hFail) k
    obtain ⟨s, hs⟩ := not_forall.mp hnBad
    exact ⟨n, s, hn, (not_imp.mp hs).1, lt_of_not_ge (not_imp.mp hs).2⟩
  choose φ s hφ hs hGrow using hBad
  have hCofinal : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨M, _, hBound⟩ := (h φ hCofinal s hs).1.bounded
  have hLarge : ∀ᶠ n : ℕ in atTop, M m ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨n, hn, hLargeN⟩ := (hBound.and hLarge).exists
  exact (not_lt_of_ge ((hn m).trans hLargeN)) (hGrow n)

/-- Above the lower shell threshold, the scaled meeting frequency lies below
the inverse square root of the dated radius. -/
theorem broad_tangent_meeting {c : Constants} {L : ℕ → ℝ} {j : ℕ → ℕ}
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop)
    (h : ∀ᶠ n in atTop, (r (j n)) ^ (2 / 3 : ℝ) ≤ (L n) ^ (98 / 100 : ℝ)) :
    ∀ᶠ n in atTop, ∀ s : ℝ, (L n) ^ (98 / 100 : ℝ) ≤ s →
      c.length * (6 / s) ≤ (Real.sqrt (r (j n)))⁻¹ := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hrj : Tendsto (fun n => r (j n)) atTop atTop := hr.comp hj
  have hRadialPower : Tendsto (fun n => (r (j n)) ^ (1 / 6 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hrj
  have hLarge := hRadialPower.eventually_ge_atTop (6 * c.length)
  filter_upwards [hL.eventually_gt_atTop 0, hrj.eventually_gt_atTop 0, h, hLarge]
    with n hLn hRn hMeet hScale
  intro s hs
  have hs₀ : 0 < s := (Real.rpow_pos_of_pos hLn _).trans_le hs
  have hSqrt : 0 < Real.sqrt (r (j n)) := Real.sqrt_pos.2 hRn
  have hTransfer : (6 * c.length) * Real.sqrt (r (j n)) ≤ s := by
    calc
      _ ≤ (r (j n)) ^ (1 / 6 : ℝ) * Real.sqrt (r (j n)) :=
        mul_le_mul_of_nonneg_right hScale hSqrt.le
      _ = (r (j n)) ^ (2 / 3 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hRn]
        norm_num
      _ ≤ s := hMeet.trans hs
  calc
    _ = (6 * c.length) / s := by ring
    _ ≤ 1 / Real.sqrt (r (j n)) :=
      (div_le_div_iff₀ hs₀ hSqrt).2 (by simpa only [one_mul] using hTransfer)
    _ = _ := one_div _

end QG.Scalar.Dynamics.Radiation
