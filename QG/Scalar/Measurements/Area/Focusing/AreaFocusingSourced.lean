import QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngular
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingGeometry
import QG.Scalar.Measurements.Area.Focusing.AreaSourceActualBlankSquare

/-! The sourced probe and geometric area expansion use the same admitted inverse. -/

noncomputable section
open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition QG.Canonical.AreaSource
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

/-- Along the original matched rays, radial integrability follows from the
continuous second radius derivative and the cone equation. The integrated
radial source is measurable in angle whenever the endpoint radius is. -/
theorem weakBundle_focusing_radial_regular_of_radius {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U) :
    let y := toEnergy c f
    let g := fun v : ℝ => metricPath c e.lift (e.flow (v • y))
    let φ := fun v : ℝ => scalarPath (e.flow (v • y))
    let R := fun v (n : Angle) t => Real.sqrt (radiusSq (g v) (U v) t n.val)
    let P := fun v (n : Angle) t => rayFocusingDensity c (g v) (φ v) (U v) n.val t
    let W := fun v n => ∫ t in (0 : ℝ)..I.B, (I.B-t) * R v n t * P v n t
    (∀ᶠ v in 𝓝 (0 : ℝ), (∀ n : Angle, ContDiffOn ℝ 2 (R v n) (Icc 0 I.B)) ∧
      AEMeasurable (fun n : Angle => R v n I.B) solid) →
    (∀ᶠ v in 𝓝 (0 : ℝ), ∀ n : Angle, ContDiffOn ℝ 2 (R v n) (Icc 0 I.B) ∧
      IntervalIntegrable (fun t => (I.B-t) * R v n t * P v n t) volume 0 I.B) ∧
      (∀ᶠ v in 𝓝 (0 : ℝ), AEMeasurable (W v) solid) := by
  intro y g φ R P W hRadius
  have hb : 0 < I.B := by unfold Band.B; linarith [I.inside.1, I.inside.2]
  let k := 4 * Real.pi * c.G
  have hk : k ≠ 0 := by dsimp [k]; positivity [c.gravity]
  have hReg : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ n : Angle, ContDiffOn ℝ 2 (R v n) (Icc 0 I.B) ∧
      IntervalIntegrable (fun t => (I.B-t) * R v n t * P v n t) volume 0 I.B := by
    filter_upwards [hRadius, (hBundle.2.2 I.B hb).1] with v hRv hCone
    intro n
    refine ⟨hRv.1 n, (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).2 ?_⟩
    let V := iteratedDerivWithin 2 (R v n) (Icc 0 I.B)
    have hV : ContinuousOn V (Icc 0 I.B) :=
      (hRv.1 n).continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hb)
    have hW : ContinuousOn (fun t => (I.B-t) * (V t / (-k))) (Icc 0 I.B) :=
      (continuousOn_const.sub continuousOn_id).mul (hV.div_const _)
    apply (hW.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self |>.congr_fun
    · intro t ht
      have hWithin : V t = iteratedDeriv 2 (R v n) t := by
        simp only [V, iteratedDerivWithin, iteratedDeriv, ← iteratedFDerivWithin_univ]
        exact congrArg (fun (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ) ℝ) =>
          D (fun _ => 1)) (iteratedFDerivWithin_congr_set (𝕜 := ℝ) (f := R v n) (Filter.eventuallyEqSet_univ.mpr
            (Icc_mem_nhds ht.1 ht.2)) 2)
      obtain ⟨_, _, _, _, hRays⟩ := hCone.2
      have hConeEq : iteratedDeriv 2 (R v n) t = -k * R v n t * P v n t := by
        dsimp only [k, R, P, g, φ, y, rayFocusingDensity]
        simpa only [neg_mul] using
          ((hRays n.val (mem_sphere_zero_iff_norm.mp n.property)).2.2.2 t ⟨ht.1, ht.2.le⟩).2
      change (I.B-t) * (V t / (-k)) = (I.B-t) * R v n t * P v n t
      rw [hWithin, hConeEq]
      field_simp [hk]
    · exact measurableSet_Ioo
  refine ⟨hReg, ?_⟩
  filter_upwards [hRadius, weakBundle_radius_raychaudhuri_integral hBundle hReg] with v hRv hEq
  have hW : W v = fun n => (I.B - R v n I.B) / k := by
    funext n
    apply (eq_div_iff hk).2
    have h := hEq n
    change R v n I.B = I.B - k * W v n at h
    linarith
  rw [hW]
  exact (aemeasurable_const.sub hRv.2).div_const k

/-- For a finite reconstruction of the signed first variations, the
assigned physical source and the geometric area use the same quadratic
coefficient. The analytic premises concern the original signed family,
uniformly in angle and affine radius on the fixed observing interval. -/
theorem areaSource_focusing_of_assigned_finite_variations {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile} {S : Set Species}
    (B : QG.Canonical.Null.FlatInverse e H I) (w : Field x) (hY : B.Admitted Y)
    (hS : chosen S Y) {factors : Factors x} (hAssigned : Assigned x factors)
    (a : Shear c) (T : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = a.boundary T b)
    (F : Finset ModeIndex) (q : ℝ → ModeIndex → ℝ)
    {Ms MA Ds DA DI DR : ℝ}
    (hMs : 0 ≤ Ms) (hMA : 0 ≤ MA) (hDs : 0 ≤ Ds) (hDA : 0 ≤ DA)
    (hDI : 0 ≤ DI) (hDR : 0 ≤ DR) :
    let y := toEnergy c (B.test Y)
    let U := B.bundle Y
    let g := fun v : ℝ => metricPath c e.lift (e.flow (v • y))
    let φ := fun v : ℝ => scalarPath (e.flow (v • y))
    let s₀ := fun (n : Space3) t => deriv (fun v : ℝ => φ v (U v n t)) 0
    let A₀ := fun (n : Space3) t => deriv (fun v : ℝ => shape (g v) (U v) n t) 0
    let s := fun (n : Angle) t => deriv (s₀ n.val) t
    let A := fun (n : Angle) t => deriv (A₀ n.val) t
    let R := fun v (n : Angle) t => Real.sqrt (radiusSq (g v) (U v) t n.val)
    let D := QG.Canonical.Null.loss e I (B.test Y) U
    (∀ (n : Angle) t, t ∈ Ioo 0 I.B → s₀ n.val t = focusingScalarExpansion H F (q t) n) →
    (∀ (n : Angle) t, t ∈ Ioo 0 I.B → A₀ n.val t = c.kappa • focusingTensorExpansion H F (q t) n) →
    (∀ n t, t ∈ Ioc 0 I.B → |s n t| ≤ Ms) →
    (∀ n t, t ∈ Ioc 0 I.B → ‖A n t‖ ≤ MA) →
    (∀ᶠ v in 𝓝 (0 : ℝ), (∀ n : Angle, ContDiffOn ℝ 2 (R v n) (Icc 0 I.B)) ∧
      AEMeasurable (fun n : Angle => R v n I.B) solid) →
    (∀ᶠ v in 𝓝 (0 : ℝ), ∀ n : Angle, ∀ t ∈ Ioc 0 I.B,
      |deriv (φ v ∘ U v n.val) t - v * s n t| ≤ Ds * |v|^2 ∧
      ‖deriv (shape (g v) (U v) n.val) t - v • A n t‖ ≤ DA * |v|^2 ∧
      ‖(shape (g v) (U v) n.val t)⁻¹ - 1‖ ≤ DI * |v| ∧
      |R v n t - t| ≤ DR * |v|) →
    ContDiffAt ℝ 2 D 0 →
    Sourced w I S Y B.test ∧ ContDiffAt ℝ 2 D 0 ∧
      iteratedDeriv 2 D 0 / 2 = coefficient c I Y ∧
      ∃ K > (0 : ℝ), Remainder D (coefficient c I Y) K ∧
        ∀ᶠ L : ℝ in atTop, |B.areaLoss Y L - coefficient c I Y| ≤ K/L := by
  intro y U g φ s₀ A₀ s A R D hScalar hTensor hs hA hRadius hJets hSmooth
  have hBundle : QG.Canonical.Null.WeakBundle e H I Y (B.test Y) U := B.traces Y hY.1 hY.2
  obtain ⟨hRad, hAngularInt, hAngular⟩ :=
    weakBundle_focusing_angular_of_finite_variations hBundle hY.1 F q hScalar hTensor
  obtain ⟨hReg, hW⟩ := weakBundle_focusing_radial_regular_of_radius hBundle hRadius
  obtain ⟨K, hK, hRemainder⟩ :=
    weakBundle_focusing_remainder_of_density_estimates hBundle s A hMs hMA hDs hDA hDI hDR
      hs hA hRad hAngularInt.aemeasurable hAngular hReg hW hJets
  exact ⟨areaSource_sourced_of_assigned B w hY.1 hS hAssigned a T b hBoundary, hSmooth,
    secondVariation_of_cubic_remainder hSmooth hRemainder, K, hK, hRemainder,
    areaLoss_eventually_of_remainder B hRemainder⟩

end QG.Scalar.Laboratory
