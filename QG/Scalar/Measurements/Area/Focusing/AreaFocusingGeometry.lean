import QG.Scalar.Measurements.Area.Focusing.AreaFocusingRemainder
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSecondVariation

/-! Apply the geometric estimates to the original area term in RarePrior. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Laboratory

theorem areaLoss_eventually_of_remainder {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    (B : QG.Canonical.Null.FlatInverse e H I) {A K : ℝ}
    (hRem : QG.Canonical.AreaSource.Remainder
      (QG.Canonical.Null.loss e I (B.test Y) (B.bundle Y)) A K) :
    ∀ᶠ L : ℝ in atTop, |B.areaLoss Y L - A| ≤ K/L := by
  have hinv : Tendsto (fun L : ℝ => 1/L) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  filter_upwards [hinv.eventually hRem, eventually_gt_atTop (0 : ℝ)] with L hL hpos
  have hOne (u : ℝ) : L^2*u - A = L^2 * (u - A*(1/L)^2) := by
    field_simp [hpos.ne']
  rw [QG.Canonical.Null.FlatInverse.areaLoss, hOne, abs_mul,
    abs_of_nonneg (sq_nonneg L)]
  calc
    L^2 * |QG.Canonical.Null.loss e I (B.test Y) (B.bundle Y) (1/L) - A * (1/L)^2| ≤
        L^2 * (K * |1/L|^3) :=
      mul_le_mul_of_nonneg_left hL (sq_nonneg L)
    _ = K/L := by
      rw [abs_of_nonneg (by positivity)]
      field_simp [hpos.ne']

/-- The second derivative and cubic bound on the original geometric loss.
The inputs concern smoothness, the uniform weighted source expansion and
the angular identification, all on the selected rays. -/
theorem flatInverse_focusing_of_weighted_ray_estimates {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    (B : QG.Canonical.Null.FlatInverse e H I) (hY : B.Admitted Y)
    {J : Angle → ℝ} (hJ : Integrable J solid)
    (hAngular : I.B * (∫ n, J n ∂solid) = focus I Y)
    {C M : ℝ} (hC : 0 ≤ C) :
    let y := toEnergy c (B.test Y)
    let U := B.bundle Y
    let g := fun a : ℝ => metricPath c e.lift (e.flow (a • y))
    let φ := fun a : ℝ => scalarPath (e.flow (a • y))
    let R := fun a (n : Angle) t => Real.sqrt (radiusSq (g a) (U a) t n.val)
    let P := fun a (n : Angle) t => rayFocusingDensity c (g a) (φ a) (U a) n.val t
    let W := fun a n => ∫ t in (0 : ℝ)..I.B, (I.B-t) * R a n t * P a n t
    let D := QG.Canonical.Null.loss e I (B.test Y) U
    ContDiffAt ℝ 2 D 0 →
    (∀ᶠ a in 𝓝 (0 : ℝ), ∀ n : Angle, ContDiffOn ℝ 2 (R a n) (Icc 0 I.B) ∧
      IntervalIntegrable (fun t => (I.B-t) * R a n t * P a n t) volume 0 I.B) →
    (∀ᶠ a in 𝓝 (0 : ℝ), Integrable (W a) solid ∧ Integrable (fun n => (W a n)^2) solid ∧
      ∀ n, |W a n - a^2 * J n| ≤ C * |a|^3 ∧ |W a n| ≤ M * |a|^2) →
    iteratedDeriv 2 D 0 / 2 = 8 * Real.pi * c.G * focus I Y ∧
      ∃ K > (0 : ℝ), QG.Canonical.AreaSource.Remainder D (8 * Real.pi * c.G * focus I Y) K ∧
        ∀ᶠ L : ℝ in atTop, |B.areaLoss Y L - 8 * Real.pi * c.G * focus I Y| ≤ K/L := by
  intro y U g φ R P W D hSmooth hReg hW
  obtain ⟨K, hK, hRem⟩ := weakBundle_focusing_remainder
    (B.traces Y hY.1 hY.2) hJ hAngular hC hReg hW
  exact ⟨secondVariation_of_cubic_remainder hSmooth hRem,
    K, hK, hRem, areaLoss_eventually_of_remainder B hRem⟩

end QG.Scalar.Laboratory
