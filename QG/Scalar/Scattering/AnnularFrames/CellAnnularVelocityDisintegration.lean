import QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityCoordinates
import QG.Scalar.Scattering.Radial.OccupationLogMassProduct

/-! The exact timelike occupation disintegration in total velocity and log mass. -/

noncomputable section
open MeasureTheory Set Function
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame Canonical.LogMass

set_option maxHeartbeats 1300000

open private temporal temporal_pos temporal_sq from QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityCoordinates

private theorem temporal_measurable : Measurable temporal := by
  unfold temporal velocityFour
  fun_prop

/-- At fixed invariant mass, spatial momentum Lebesgue measure becomes the
velocity measure multiplied by the exact density m³u⁰. -/
theorem lintegral_velocity_scale {m : ℝ} (hm : 0 < m) {f : Space3 → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ v, f v ∂volume) =
      ∫⁻ u, ENNReal.ofReal (m ^ 3 * temporal u) * f (m • u) ∂velocityMeasure := by
  let g (u : Space3) := f (m • u)
  have hg : Measurable g := hf.comp (measurable_const_smul _)
  have hscale : (∫⁻ v : Space3, g (m⁻¹ • v)) = ENNReal.ofReal (m ^ 3) * ∫⁻ u, g u := by
    have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
    have hs : Measurable (fun v : Space3 => m⁻¹ • v) := measurable_const_smul _
    rw [← lintegral_map (μ := (volume : Measure Space3)) hg hs,
      Measure.map_addHaar_smul volume (inv_ne_zero hm.ne'),
      lintegral_smul_measure, smul_eq_mul, hdim, inv_pow, inv_inv,
      abs_of_nonneg (pow_nonneg hm.le _)]
  have hd : Measurable (fun u => ENNReal.ofReal (temporal u)⁻¹) :=
    ENNReal.measurable_ofReal.comp temporal_measurable.inv
  have hw : Measurable (fun u => ENNReal.ofReal (m ^ 3 * temporal u) * g u) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul temporal_measurable)).mul hg
  calc
    _ = ∫⁻ v : Space3, g (m⁻¹ • v) := by simp [g, smul_inv_smul₀ hm.ne']
    _ = ENNReal.ofReal (m ^ 3) * ∫⁻ u, g u := hscale
    _ = _ := by
      rw [← lintegral_const_mul _ hg]
      change (∫⁻ u : Space3, ENNReal.ofReal (m ^ 3) * g u) =
        ∫⁻ u, ENNReal.ofReal (m ^ 3 * temporal u) * g u ∂velocityMeasure
      have he := lintegral_withDensity_eq_lintegral_mul (volume : Measure Space3) hd hw
      change _ = (∫⁻ u, ENNReal.ofReal (m ^ 3 * temporal u) * g u
        ∂volume.withDensity (fun u => ENNReal.ofReal (temporal u)⁻¹))
      rw [he]
      apply lintegral_congr
      intro u
      change ENNReal.ofReal (m ^ 3) * g u =
        ENNReal.ofReal (temporal u)⁻¹ * (ENNReal.ofReal (m ^ 3 * temporal u) * g u)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (temporal_pos u).le)]
      congr 2
      field_simp [(temporal_pos u).ne']

private theorem momentumAt_velocity (ϑ : Cutoff) (y : ℝ) (u : Space3) :
    momentumAt ϑ (massAt ϑ y • u) y = massAt ϑ y • velocityFour u := by
  have hm := massAt_pos ϑ y
  apply Prod.ext
  · change Real.sqrt (‖massAt ϑ y • u‖ ^ 2 + massAt ϑ y ^ 2) = massAt ϑ y * temporal u
    rw [norm_smul, Real.norm_of_nonneg hm.le, ← Real.sqrt_sq (mul_nonneg hm.le (temporal_pos u).le)]
    congr 1
    rw [mul_pow, mul_pow, temporal_sq]
    ring
  · rfl

private theorem measurable_shell_integral (ϑ : Cutoff) (n : ℕ)
    {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun z : Space3 × ℝ =>
      ∫⁻ q, F (shellAt q (massAt ϑ z.2) (momentumAt ϑ z.1 z.2))
        ∂occupationRestMeasure n) := by
  let reorder (z : (Space3 × ℝ) × Shell (2+n)) : OccupationLogMassSpace n :=
    ((z.1.1, z.2), z.1.2)
  have hr : Measurable reorder :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have h : Measurable (fun z : (Space3 × ℝ) × Shell (2+n) =>
      F (occupationLogMassShell ϑ (reorder z))) :=
    hF.comp ((measurable_occupationLogMassShell ϑ n).comp hr)
  exact h.lintegral_prod_right' (ν := occupationRestMeasure n)

private theorem velocity_density (ϑ : Cutoff) (n : ℕ) (y : ℝ) (u : Space3) :
    let m := massAt ϑ y
    m ^ 3 * temporal u * halfDensity (2+n) m (momentumAt ϑ (m • u) y).1 ^ 2 =
      m ^ (2*n+4) / (2*Real.pi)^4 := by
  dsimp only
  let m := massAt ϑ y
  have hm : 0 < m := massAt_pos ϑ y
  have hsq := halfDensity_momentumAt_sq ϑ (2+n) (m • u) y
  rw [show 2+n-2 = n by omega, momentumAt_velocity] at hsq
  change halfDensity (2+n) m (m * temporal u) ^ 2 =
    m ^ (2*n) * (m ^ 2 / (m * temporal u) / (2*Real.pi)^4) at hsq
  change m ^ 3 * temporal u * halfDensity (2+n) m (momentumAt ϑ (m • u) y).1 ^ 2 = _
  rw [momentumAt_velocity]
  change m ^ 3 * temporal u * halfDensity (2+n) m (m * temporal u) ^ 2 = _
  rw [hsq, pow_add]
  have hpi : (2 * Real.pi)^4 ≠ 0 := by positivity
  field_simp [hm.ne', (temporal_pos u).ne', hpi]
  ring

/-- In total velocity coordinates the occupation packet measure has a mass-only
density with respect to log-mass Lebesgue, velocity and unit-rest measures. -/
theorem lintegral_occupationPacketMeasure_velocity (ϑ : Cutoff) (n : ℕ)
    {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂occupationPacketMeasure n) =
      ∫⁻ y : ℝ, ENNReal.ofReal (massAt ϑ y ^ (2*n+4) / (2 * Real.pi)^4) *
        ∫⁻ u : Space3, ∫⁻ q, F (shellAt q (massAt ϑ y) (massAt ϑ y • velocityFour u))
          ∂occupationRestMeasure n ∂velocityMeasure := by
  let G (v : Space3) (y : ℝ) :=
    ENNReal.ofReal (halfDensity (2+n) (massAt ϑ y) (momentumAt ϑ v y).1 ^ 2) *
      ∫⁻ q, F (shellAt q (massAt ϑ y) (momentumAt ϑ v y)) ∂occupationRestMeasure n
  have hG : Measurable (uncurry G) := by
    have hw : Measurable (fun z : Space3 × ℝ =>
        ENNReal.ofReal (halfDensity (2+n) (massAt ϑ z.2) (momentumAt ϑ z.1 z.2).1 ^ 2)) := by
      have hplace : Measurable (fun z : Space3 × ℝ => ((z.1, (0 : Shell (2+n))), z.2)) :=
        (measurable_fst.prodMk measurable_const).prodMk measurable_snd
      have h := (measurable_occupationLogMassWeight ϑ n).comp hplace
      simpa only [Function.comp_def, occupationLogMassWeight] using h
    exact hw.mul (measurable_shell_integral ϑ n hF)
  calc
    _ = (∫⁻ v : Space3, ∫⁻ y : ℝ, G v y) :=
      lintegral_occupationPacketMeasure_logMass ϑ n hF
    _ = (∫⁻ y : ℝ, ∫⁻ v : Space3, G v y) :=
      lintegral_lintegral_swap (μ := volume) (ν := volume) (f := G) hG.aemeasurable
    _ = _ := lintegral_congr fun y => ?_
  let m := massAt ϑ y
  have hm : 0 < m := massAt_pos ϑ y
  have hsection : Measurable (fun v : Space3 => (v, y)) :=
    measurable_id.prodMk measurable_const
  have hg₀ := hG.comp hsection
  have hg : Measurable (fun v : Space3 => G v y) := by
    simpa only [Function.comp_def, Function.uncurry] using hg₀
  refine (lintegral_velocity_scale (m := m) (f := fun v => G v y) hm hg).trans ?_
  let w (u : Space3) := ∫⁻ q, F (shellAt q m (m • velocityFour u)) ∂occupationRestMeasure n
  have harg : Measurable (fun u : Space3 => (m • u, y)) :=
    (measurable_const_smul m).prodMk measurable_const
  have hopt : w = fun u : Space3 => ∫⁻ q,
      F (shellAt q (massAt ϑ y) (momentumAt ϑ (m • u) y)) ∂occupationRestMeasure n := by
    funext u
    rw [momentumAt_velocity]
  have hwm : Measurable w := by
    rw [hopt]
    have h := (measurable_shell_integral ϑ n hF).comp harg
    simpa only [Function.comp_def] using h
  change (∫⁻ u, ENNReal.ofReal (m^3 * temporal u) * G (m • u) y ∂velocityMeasure) =
    ENNReal.ofReal (m^(2*n+4) / (2*Real.pi)^4) * ∫⁻ u, w u ∂velocityMeasure
  refine Eq.trans ?_ (lintegral_const_mul _ hwm)
  refine lintegral_congr fun u => ?_
  have hGform : G (m • u) y =
      ENNReal.ofReal (halfDensity (2+n) m (momentumAt ϑ (m • u) y).1 ^ 2) * w u := by
    rw [hopt]
  rw [hGform, ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hm.le _) (temporal_pos u).le)]
  exact congrArg (fun r : ℝ => ENNReal.ofReal r * w u) (velocity_density ϑ n y u)

end QG.Scalar.Scattering.AnnularFrame
