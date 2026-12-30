import QG.Scalar.Laboratory.Communication.Probes.ProfileContinuity
import QG.Scalar.Laboratory.Communication.Probes.Smoothing
import QG.Approximation.Symbols.Shrink

/-! Dilation of the common spatial profile. Translating it changes the
centre of the outside bump by the width times the shift, and that of
each inner probe by the reciprocal cutoff times the same shift. -/

noncomputable section

open Metric SchwartzMap

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Fields Canonical.AppliedStress

set_option autoImplicit false

private def profileDilation (n : ℕ) : Test →L[ℝ] Test :=
  ((n+1:ℝ)^3) • compCLMOfContinuousLinearEquiv ℝ
    (QG.Approximation.shrink (show 0 < (n+1:ℝ) by positivity)).symm

/-- The stage probe as a linear map on the entire Schwartz space. -/
def profileBump (n : ℕ) (a : Space3) : Test →L[ℝ] Test :=
  (compSubConstCLM ℝ a).comp (profileDilation n)

theorem profileBump_continuous (n : ℕ) :
    Continuous (fun p : Space3 × Test => profileBump n p.1 p.2) :=
  profile_translation_continuous.comp
    (continuous_fst.prodMk ((profileDilation n).continuous.comp continuous_snd))

theorem profileBump_eq (R : Smoothing) (n : ℕ) (a : Space3) :
    profileBump n a R.u = labSplitBump R n a := by
  ext y
  exact ((labSplit_bump R n a).2 y).symm

theorem profileBump_shift (R : Smoothing) (n : ℕ) (a z : Space3) :
    profileBump n a (compSubConstCLM ℝ z R.u) =
      labSplitBump R n (a + (n+1:ℝ)⁻¹ • z) := by
  ext y
  rw [(labSplit_bump R n _).2]
  change (n+1:ℝ)^3 * R.u ((n+1:ℝ) • (y-a) - z) = _
  rw [← sub_sub, smul_sub (n+1:ℝ) (y-a), smul_inv_smul₀ (by positivity : (n+1:ℝ) ≠ 0)]

/-- A fixed compact support for the functional on unrestricted tests. -/
def profileWindow {ρ : ℝ} (hρ : 0 < ρ) (r : Space3) : ContDiffBump r :=
  ⟨2*ρ, 3*ρ, by positivity, by linarith⟩

/-- The window is one on every translated physical integrand with
shift at most one. The outer centre includes the change of variable
for the two inner probes. -/
theorem profileWindow_shift (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (r a z : Space3)
    (hz : ‖z‖ ≤ 1) (δ : ℝ) :
    profileWindow hρ r a * (compSubConstCLM ℝ z R.u (ρ⁻¹ • (a-r)) / ρ ^ 3) =
      centerBump R ρ (r + (ρ+δ) • z) (a + δ • z) := by
  have hshift : ρ⁻¹ • (a + δ • z - (r + (ρ+δ) • z)) = ρ⁻¹ • (a-r) - z := by
    rw [show a + δ • z - (r + (ρ+δ) • z) = (a-r) - ρ • z by rw [add_smul]; abel,
      smul_sub, inv_smul_smul₀ hρ.ne']
  rw [centerBump, hshift]
  change profileWindow hρ r a * (R.u (ρ⁻¹ • (a-r) - z) / ρ^3) = _
  by_cases hu : ρ⁻¹ • (a-r) - z ∈ tsupport R.u
  · have hs := R.space.2.2.1 hu
    rw [mem_ball, dist_zero_right] at hs
    have hnorm := norm_add_le (ρ⁻¹ • (a-r) - z) z
    rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)] at hnorm
    have ha : a ∈ closedBall r (2 * ρ) := by
      rw [mem_closedBall, dist_eq_norm, mul_comm]
      apply (inv_mul_le_iff₀ hρ).mp
      linarith only [hz, hs, hnorm]
    rw [(profileWindow hρ r).one_of_mem_closedBall ha, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hu, zero_div, mul_zero]

end QG.Scalar.Measurements.Laboratory
