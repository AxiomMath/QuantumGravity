import QG.Scalar.Geometry.Radial.Mesh.RadialStageData
import QG.Geometry.Constraints.NewtonSurface
import QG.Scalar.Geometry.Normalization.Vacuum

/-! The native spherical projection fixes radial scalar data. The native
taper then has a uniform norm error controlled by one extra Fourier order. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BH.FractionSymbol

/-- The normalization in the native spherical projection has precisely
the real mass of the solid-angle measure. -/
theorem spherical_of_radialScalar {z : Amp} (hz : radialScalar z) :
    spherical z = scalar z := by
  have hmass : solid.real univ = 4 * Real.pi := QG.Geometry.angular_mass
  funext k i
  rcases i with i | ⟨⟩
  · rfl
  · change ((∫ n : Angle, z (‖k‖ • (n : Space3)) sc ∂solid) / (4 * Real.pi : ℝ)) = z k sc
    have he (n : Angle) : z (‖k‖ • (n : Space3)) sc = z k sc := by
      apply hz
      rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, mul_one,
        Real.norm_of_nonneg (norm_nonneg _)]
    simp only [he, integral_const, hmass, Complex.real_smul, Complex.ofReal_mul]
    apply mul_div_cancel_left₀
    exact_mod_cast (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) Real.pi_ne_zero)

/-- On a radial input the native centre is zero, so the radial datum is
the radial scalar part multiplied by the native taper. -/
theorem stage_radialData_of_radialScalar {s : Schedule} {j : ℕ} (S : Stage s j)
    {z : Amp} (hz : radialScalar z) :
    S.radialData z = weightedAmp (scalar z) (fun k => S.taper ‖k‖) := by
  have htr : DS.translate 0 z = z := by
    funext k i
    simp [DS.translate, cis]
  let q := weightedAmp z (fun k => S.taper ‖k‖)
  have hr : radialScalar q := by
    intro k k' h
    change S.taper ‖k‖ • z k sc = S.taper ‖k'‖ • z k' sc
    rw [h, hz k k' h]
  rw [Stage.radialData, S.centre_zero hz, neg_zero, htr, spherical_of_radialScalar hr]
  funext k i
  rcases i with i | ⟨⟩
  · change (0 : ℂ) = S.taper ‖k‖ • (0 : ℂ)
    rw [smul_zero]
  · rfl

/-- A fixed radial datum needs only the native taper. At every stage its
order-`m` error is at most `2 / band` times the order-`m+1` Fourier norm
of the untapered scalar energy. This estimate is uniform in the input. -/
theorem stage_radialData_xNorm_error {s : Schedule} {j m : ℕ} (S : Stage s j)
    {z : Amp} (hz : radialScalar z)
    (hy : X (m + 1) (toEnergy units (scalar z))) :
    X m (toEnergy units (S.radialData z) - toEnergy units (scalar z)) ∧
    xNorm m (toEnergy units (S.radialData z) - toEnergy units (scalar z)) ≤
      (2 / s.band j) * xNorm (m + 1) (toEnergy units (scalar z)) := by
  let y := toEnergy units (scalar z)
  let w (k : Space3) := bracket k ^ m * (S.taper ‖k‖ - 1)
  have hband : 0 < s.band j := ((s.slow _ (by simp)).2.2 j)
  have hstep : Continuous (fun r => 1 - S.taper r) := (S.taperStep.2.1 0).continuous
  have ht : Continuous S.taper := by
    have hc : Continuous (fun t => 1 - (1 - S.taper t)) := continuous_const.sub hstep
    simpa only [sub_sub_cancel] using hc
  have hw : Measurable w := by dsimp [w, bracket]; fun_prop
  have hzero (r : ℝ) (hr : r ≤ s.band j / 2) : S.taper r - 1 = 0 := by
    linarith [S.taperStep.2.2.2.1 _ hr]
  have hrange (r : ℝ) : 0 ≤ 1 - S.taper r ∧ 1 - S.taper r ≤ 1 := by
    have hmon := S.taperStep.2.2.1
    have hl := hmon (min_le_right (s.band j / 2) r)
    have hh := hmon (le_max_right (s.band j) r)
    rw [S.taperStep.2.2.2.1 _ (min_le_left _ _)] at hl
    rw [S.taperStep.2.2.2.2 _ (le_max_left _ _)] at hh
    exact ⟨hl, hh⟩
  have hbound (k : Space3) : |w k| ≤ (2 / s.band j) * bracket k ^ (m + 1) := by
    have hb : 0 ≤ bracket k := Real.sqrt_nonneg _
    dsimp only [w]
    by_cases hk : ‖k‖ ≤ s.band j / 2
    · rw [hzero _ hk, mul_zero, abs_zero]
      positivity
    · have hkb : ‖k‖ ≤ bracket k := by
        unfold bracket
        exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by linarith)
      have hc : 1 ≤ (2 / s.band j) * bracket k := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hband, one_mul]
        linarith [lt_of_not_ge hk]
      rw [abs_mul, abs_of_nonneg (pow_nonneg hb m), abs_of_nonpos (by linarith [(hrange ‖k‖).1]),
        neg_sub, pow_succ, mul_comm (bracket k ^ m) (bracket k), ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hrange ‖k‖).2 (pow_nonneg hb m)).trans
        (by simpa only [one_mul, mul_one] using mul_le_mul_of_nonneg_right hc (pow_nonneg hb m))
  have he : xWeight m (toEnergy units (S.radialData z) - y) = weightedAmp y w := by
    rw [stage_radialData_of_radialScalar S hz]
    funext k i
    simp only [y, w, weightedAmp, xWeight, toEnergy, Pi.sub_apply, Pi.smul_apply, smul_smul, smul_sub]
    rw [← sub_smul]
    congr 1
    ring
  simpa only [X, xNorm, y, ← he] using weighted_amplitude_of_X hy hw hbound

/-- Uniform taper convergence for radial inputs with one additional
bounded Fourier order. Each stage can use its own admissible taper. -/
theorem stage_radialData_eventually_small_xNorm_error {s : Schedule} (S : ∀ j, Stage s j)
    (m : ℕ) {M ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z : Amp, radialScalar z → X (m+1) (toEnergy units (scalar z)) →
      xNorm (m+1) (toEnergy units (scalar z)) ≤ M →
      xNorm m (toEnergy units ((S j).radialData z) - toEnergy units (scalar z)) < ε := by
  have hband := (s.slow s.band (by simp)).1
  filter_upwards [(tendsto_atTop.1 hband) (2*M/ε + 1)] with j hj z hz hX hM
  have hb := (s.slow s.band (by simp)).2.2 j
  calc
    _ ≤ (2/s.band j) * xNorm (m+1) (toEnergy units (scalar z)) :=
      (stage_radialData_xNorm_error (S j) hz hX).2
    _ ≤ (2/s.band j) * M := mul_le_mul_of_nonneg_left hM (by positivity)
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hb]
      have h := (div_lt_iff₀ hε).1 (show 2*M/ε < s.band j by linarith)
      linarith

end QG.Scalar.Geometry
