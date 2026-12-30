import QG.Scalar.Geometry.Radial.Mesh.RadialMeshWindowDerivatives
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshDerivativeMoments

/-! A first derivative bound on the normalized windowed radial profile. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology
namespace QG.Scalar.Geometry
open QG.ScalarModel
open private radialMeshRadius_deriv from QG.Scalar.Geometry.Radial.Mesh.RadialMeshLogChart

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

/-- The square-root polar density consumes the inverse square root
of frequency, leaving one factor of the radius in the log coordinate. -/
def radialMeshNormalizedProfile (m : ℤ) (L : ℝ) (F : ℝ → ℂ) (u : ℝ) : ℂ :=
  (logMeshWindow m u * radialMeshRadius u) • F (L * radialMeshRadius u)

private theorem logMeshWindow_abs_le_one (m : ℤ) (u : ℝ) : |logMeshWindow m u| ≤ 1 := by
  have h := logMeshWindow_squares_le_one u {m}
  rw [Finset.sum_singleton, ← sq_abs] at h
  nlinarith [abs_nonneg (logMeshWindow m u)]

theorem radialMeshNormalizedProfile_contDiff {L : ℝ} (hL : 0 < L) {F : ℝ → ℂ}
    (hF : ∀ r > 0, ContDiffAt ℝ 1 F r) (m : ℤ) :
    ContDiff ℝ 1 (radialMeshNormalizedProfile m L F) := by
  have hR : ContDiff ℝ 1 radialMeshRadius := by unfold radialMeshRadius; fun_prop
  have hScale : ContDiff ℝ 1 (fun u => L * radialMeshRadius u) := contDiff_const.mul hR
  have hComp : ContDiff ℝ 1 (fun u => F (L * radialMeshRadius u)) := by
    rw [contDiff_iff_contDiffAt]
    intro u
    exact (hF _ (mul_pos hL (radialMeshRadius_pos u))).comp u hScale.contDiffAt
  exact (((logMeshWindow_smooth m).of_le (by simp)).mul hR).smul hComp

/-- The normalized amplitude and its log derivative grow at most
linearly with the local radius, with a constant common to all windows. -/
theorem radialMeshNormalizedProfile_bounds {F : ℝ → ℂ} {C D : ℝ}
    (hD : 0 ≤ D)
    (hF : ∀ r > 0, ContDiffAt ℝ 1 F r ∧ ‖F r‖ ≤ C ∧ ‖r • deriv F r‖ ≤ C)
    (hχ : ∀ m x, |deriv (logMeshWindow m) x| ≤ D)
    {L : ℝ} (hL : 0 < L) (m : ℤ) (u : ℝ) :
    ‖radialMeshNormalizedProfile m L F u‖ ≤ C * radialMeshRadius u ∧
      ‖deriv (radialMeshNormalizedProfile m L F) u‖ ≤
        C * (D + 2 * Real.log 2) * radialMeshRadius u := by
  let R := radialMeshRadius u
  have hR : 0 < R := radialMeshRadius_pos u
  let χ := logMeshWindow m
  have hw : |χ u| ≤ 1 := logMeshWindow_abs_le_one m u
  obtain ⟨hSmooth, hValue, hEuler⟩ := hF (L * R) (mul_pos hL hR)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hRad := radialMeshRadius_deriv u
  change HasDerivAt radialMeshRadius (Real.log 2 * R) u at hRad
  have hχ' : HasDerivAt χ (deriv χ u) u :=
    ((logMeshWindow_smooth m).differentiable (by simp) u).hasDerivAt
  have hDer : HasDerivAt (fun x => F (L * radialMeshRadius x))
      (Real.log 2 • ((L * R) • deriv F (L * R))) u := by
    have hd := hSmooth.differentiableAt (by norm_num) |>.hasDerivAt.scomp u (hRad.const_mul L)
    have hh : L * (Real.log 2 * R) = Real.log 2 * (L * R) := by ring
    simpa only [Function.comp_def, hh, smul_smul] using hd
  have hDerBound : ‖Real.log 2 • ((L * R) • deriv F (L * R))‖ ≤ Real.log 2 * C := by
    rw [norm_smul, Real.norm_of_nonneg hlog]
    exact mul_le_mul_of_nonneg_left hEuler hlog
  have hAmp : ‖χ u * R‖ ≤ R := by
    rw [norm_mul, Real.norm_of_nonneg hR.le, Real.norm_eq_abs]
    exact mul_le_of_le_one_left hR.le hw
  have hAmpDer : ‖deriv χ u * R + χ u * (Real.log 2 * R)‖ ≤ (D + Real.log 2) * R := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul (χ u), Real.norm_of_nonneg hR.le,
      Real.norm_of_nonneg (mul_nonneg hlog hR.le),
      Real.norm_eq_abs (deriv χ u), Real.norm_eq_abs (χ u), add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hχ m u) hR.le)
      (mul_le_of_le_one_left (mul_nonneg hlog hR.le) hw)
  constructor
  · change ‖(χ u * R) • F (L * R)‖ ≤ C * R
    rw [norm_smul, mul_comm C]
    exact mul_le_mul hAmp hValue (norm_nonneg _) hR.le
  · rw [show deriv (radialMeshNormalizedProfile m L F) u =
        (χ u * R) • (Real.log 2 • ((L * R) • deriv F (L * R))) +
          (deriv χ u * R + χ u * (Real.log 2 * R)) • F (L * R) from
        ((hχ'.mul hRad).smul hDer).deriv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul (χ u * R), norm_smul (deriv χ u * R + χ u * (Real.log 2 * R))]
    calc
      _ ≤ R * (Real.log 2 * C) + ((D + Real.log 2) * R) * C :=
        add_le_add (mul_le_mul hAmp hDerBound (norm_nonneg _) hR.le)
          (mul_le_mul hAmpDer hValue (norm_nonneg _) (mul_nonneg (add_nonneg hD hlog) hR.le))
      _ = _ := by ring

theorem radialMeshNormalizedProfile_off_support {m : ℤ} {L : ℝ} {F : ℝ → ℂ} {u : ℝ}
    (hu : 3 / 8 < |u - (m : ℝ) / 2|) :
    radialMeshNormalizedProfile m L F u = 0 ∧ deriv (radialMeshNormalizedProfile m L F) u = 0 := by
  have hO : IsOpen {y : ℝ | 3 / 8 < |y - (m : ℝ) / 2|} :=
    isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
  have he : radialMeshNormalizedProfile m L F =ᶠ[𝓝 u] (fun _ => (0 : ℂ)) := by
    filter_upwards [hO.mem_nhds hu] with y hy
    simp only [radialMeshNormalizedProfile, logMeshWindow_zero (le_of_lt hy), zero_mul, zero_smul]
  exact ⟨he.eq_of_nhds, he.deriv_eq.trans (deriv_const u 0)⟩

end QG.Scalar.Geometry
