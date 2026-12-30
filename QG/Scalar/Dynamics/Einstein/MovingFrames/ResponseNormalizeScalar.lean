import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleMotion

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge bound_smul)

set_option autoImplicit false

/-- A scalar normalization with zero first variation pays only its second variation. -/
theorem ScaleMotion.of_scalar_quadratic {H : Hilbert} {E : Spectrum H}
    {s : ResponseScale} {a : ℕ → ℝ → ℂ} {b : ℕ → ℂ} (h₀ : ∀ n, a n 0 = 1)
    (hExpand : ∀ᶠ n in atTop, Tendsto (a n) (𝓝[≠] 0) (𝓝 1) ∧
      ResponseExpansion (a n) 0 (b n))
    (hPrice : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ‖b n‖ ≤ (s.L n)^ε * (s.R n * s.R n)) :
    ScaleMotion E s (fun n t => a n t • (1 : Op H)) := by
  have hApply (n : ℕ) (t : ℝ) (v : H.E) : (a n t • (1 : Op H)) v = a n t • v := by
    rw [smul_apply, one_apply_eq_self]
  refine ⟨?_, ?_⟩
  · filter_upwards [hExpand] with n hn
    intro F v hF
    simpa only [hApply, h₀, one_smul, one_apply_eq_self] using hn.1.smul hF
  · intro p u hu
    have hNonneg : ∀ᶠ n in atTop, 0 ≤ (s.R * p) n ∧ 0 ≤ (s.R * (s.R * p)) n := by
      filter_upwards [s.range, hu.1] with n hn hp
      exact ⟨mul_nonneg (zero_le_one.trans hn.1) hp,
        mul_nonneg (zero_le_one.trans hn.1) (mul_nonneg (zero_le_one.trans hn.1) hp)⟩
    refine ⟨fun _ => 0, fun n => b n • u n, ?_,
      ScaleColumn.zero E s (hNonneg.mono fun _ hn => hn.1), ?_, ?_⟩
    · simpa only [hApply, h₀, one_smul, one_apply_eq_self] using hu
    · refine ⟨hNonneg.mono (fun _ hn => hn.2), fun m ε hε => ?_⟩
      obtain ⟨C, hC, huGraph⟩ := hu.2 m (ε / 2) (half_pos hε)
      refine ⟨C, hC, ?_⟩
      filter_upwards [huGraph, hPrice (ε / 2) (half_pos hε), s.range, hu.1]
        with n hn hb hr hp j hj
      have hR : 0 ≤ s.R n := zero_le_one.trans hr.1
      have hL : 0 < s.L n := (zero_lt_one.trans_le hr.1).trans_le hr.2
      have hPower : (s.L n)^ε = (s.L n)^(ε / 2) * (s.L n)^(ε / 2) := by
        rw [← Real.rpow_add hL, add_halves]
      apply bound_enlarge (bound_smul (b n) (hn j hj))
      calc
        _ ≤ ((s.L n)^(ε / 2) * (s.R n * s.R n)) *
            ((s.R n)^j * (C * (s.L n)^(ε / 2) * p n)) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
        _ = _ := by
          simp only [Pi.mul_apply, hPower]
          ring
    · filter_upwards [hExpand] with n hn
      simpa only [hApply, zero_smul] using hn.2.smul (u n)

end QG.Scalar.Fields
