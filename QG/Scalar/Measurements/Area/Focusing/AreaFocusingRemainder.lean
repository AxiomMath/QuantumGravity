import QG.Scalar.Measurements.Area.Focusing.AreaFocusingExpansion

/-! Sourced geometric focusing with the exact signed metric and ray germ. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Laboratory

/-- Supply the exact geometric remainder on the original inverse bundle from
the uniformly expanded, weighted Raychaudhuri integral and its angular
identification. The angular density is on the same sphere as the area. -/
theorem weakBundle_focusing_remainder {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U)
    {J : Angle → ℝ} (hJ : Integrable J solid)
    (hAngular : I.B * (∫ n, J n ∂solid) = focus I Y)
    {C M : ℝ} (hC : 0 ≤ C) :
    let y := toEnergy c f
    let g := fun a : ℝ => metricPath c e.lift (e.flow (a • y))
    let φ := fun a : ℝ => scalarPath (e.flow (a • y))
    let R := fun a (n : Angle) t => Real.sqrt (radiusSq (g a) (U a) t n.val)
    let P := fun a (n : Angle) t => rayFocusingDensity c (g a) (φ a) (U a) n.val t
    let W := fun a n => ∫ t in (0 : ℝ)..I.B, (I.B-t) * R a n t * P a n t
    (∀ᶠ a in 𝓝 (0 : ℝ), ∀ n : Angle, ContDiffOn ℝ 2 (R a n) (Icc 0 I.B) ∧
      IntervalIntegrable (fun t => (I.B-t) * R a n t * P a n t) volume 0 I.B) →
    (∀ᶠ a in 𝓝 (0 : ℝ), Integrable (W a) solid ∧ Integrable (fun n => (W a n)^2) solid ∧
      ∀ n, |W a n - a^2 * J n| ≤ C * |a|^3 ∧ |W a n| ≤ M * |a|^2) →
    ∃ K > (0 : ℝ), QG.Canonical.AreaSource.Remainder
      (QG.Canonical.Null.loss e I f U) (8 * Real.pi * c.G * focus I Y) K := by
  intro y g φ R P W hReg hExp
  have hb : 0 < I.B := by unfold Band.B; linarith [I.inside.1, I.inside.2]
  let K₀ := (8 * Real.pi * c.G * I.B) * (4 * Real.pi * C) +
    (4 * Real.pi * c.G)^2 * (4 * Real.pi * M^2)
  have hK : 0 ≤ K₀ := by dsimp [K₀]; positivity [c.gravity]
  refine ⟨K₀ + 1, by linarith, ?_⟩
  have hNear : ∀ᶠ a : ℝ in 𝓝 0, |a| ≤ 1 := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)] with a ha
    exact abs_le.mpr ⟨ha.1.le, ha.2.le⟩
  have hVolterra := weakBundle_radius_raychaudhuri_integral hBundle hReg
  filter_upwards [hNear, hVolterra, hExp] with a ha hR hW
  have he := cone_area_focusing_error (a := a) hb ha hW.1 hW.2.1 hJ hR
    (fun n => (hW.2.2 n).1) (fun n => (hW.2.2 n).2)
  change |(4 * Real.pi * I.B^2 - area (g a) (U a) I.B) -
    (8 * Real.pi * c.G * focus I Y) * a^2| ≤ (K₀ + 1) * |a|^3
  rw [← hAngular, ← mul_assoc (8 * Real.pi * c.G)]
  exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end QG.Scalar.Laboratory
