import QG.Scalar.Fields.Newton.Angular.HighAngularShell
import QG.Scalar.Integration.Propagation.RegisteredConeMesh

/-! The inactive side of the physical charge cut at the tolerance
chosen after the polynomials. Both powers are uniform in the dyad. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.CellRegion Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredContinuation (coneWidthPrice cone_taper_subpower)

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem high_width_miss {c : Constants} {x : Realized c} {W : Windows} {a : ℝ}
    {m : ℕ} (A : Data x W a m)
    (width : ∀ B > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ i ≥ m, scale i ≤ B*L →
      1 + (A.profiles.epsilon (W.stage (scale i)))⁻¹ ≤ L^(1/100:ℝ)) :
    ∀ᶠ L : ℝ in atTop, ∀ (d : ℝ) (P₀ : Space3),
      L ^ (99/100 : ℝ) / 4 ≤ d → d ≤ 2 * L → d - ‖P₀‖ ≤ L ^ (95/100 : ℝ) →
      ∀ (n : ℕ) (k : Shell n),
        |(freeTotal c.hbar k).1 - d| ≤ L ^ (9/10 : ℝ) →
        ‖(freeTotal c.hbar k).2 - P₀‖ ≤ L ^ (9/10 : ℝ) →
        k ∉ activeSet c W A.profiles a A.carrierStart m n := by
  let g := c.mass * a
  have hg : 0 < g := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) A.a_pos
  have widths := width (8/g) (div_pos (by norm_num) hg)
  have onset := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)).eventually_ge_atTop
    (16 * g * scale m)
  filter_upwards [high_angular_outside A, widths, onset, eventually_gt_atTop 0]
    with L outside taper large hL d P₀ hd hu gap
  refine outside d P₀ hd gap ?_
  intro i hlo hhi
  have hm : scale m ≤ scale i := by
    apply le_of_mul_le_mul_left _ hg
    exact le_trans (by linarith only [large, hd] : g * scale m ≤ d/4) hlo
  have hR : scale i ≤ (8/g)*L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg, mul_comm (scale i)]
    exact hhi.trans (by linarith only [hu])
  have hi : m ≤ i := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hm
  have hInv := taper i hi hR
  rw [show (-1/100 : ℝ) = -(1/100) by ring, Real.rpow_neg hL.le]
  exact (inv_le_comm₀ (Real.rpow_pos_of_pos hL _) (A.profiles.epsilon_pos _)).mpr
    ((le_add_of_nonneg_left zero_le_one).trans hInv)

/-- Inside the moving energy and momentum box the fitted active
projector vanishes sectorwise. The price is paid on the mesh of
the same profile as the projector. -/
theorem high_profile_miss {c : Constants} {x : Realized c} {W : Windows} {a : ℝ}
    {m : ℕ} (A : Data x W a m)
    (paid : ∀ r ≥ scale m,
      Real.exp ((W.stage r : ℝ)^4) ≤ r ∧ coneWidthPrice A.profiles (W.stage r) ≤ r) :
    ∀ᶠ L : ℝ in atTop, ∀ (d : ℝ) (P₀ : Space3),
      L ^ (99/100 : ℝ) / 4 ≤ d → d ≤ 2 * L → d - ‖P₀‖ ≤ L ^ (95/100 : ℝ) →
      ∀ (n : ℕ) (k : Shell n),
        |(freeTotal c.hbar k).1 - d| ≤ L ^ (9/10 : ℝ) →
        ‖(freeTotal c.hbar k).2 - P₀‖ ≤ L ^ (9/10 : ℝ) →
        k ∉ activeSet c W A.profiles a A.carrierStart m n := by
  apply high_width_miss A
  intro B hB
  filter_upwards [cone_taper_subpower A.profiles hB (by norm_num : (0:ℝ) < 1/100)]
    with L taper i hi hR
  have hm : scale m ≤ scale i := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
  obtain ⟨hExp,hWidth⟩ := paid _ hm
  exact (taper _ (hExp.trans hR) (hWidth.trans hR)).2

end QG.Scalar.Fields
