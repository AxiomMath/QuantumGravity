import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBondiSub
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterGaugeZero
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLowChart

/-! The non-odd master read of a local Bondi displacement on the positive low chart. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Canonical.Null (tangentBlock tangentMix)
open private regularSphere_move move_difference_germ seedMasterBondiWave_sub
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBondiSub
open private seedMasterEven_angular_ge from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven

set_option maxHeartbeats 1200000

/-- The global and local Bondi displacements give the same non-odd master read on the low chart. -/
theorem stationShiftGauge {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ (L : SeedMasterLowChart P) {a : QuotientPoint}, a ∈ L.positive →
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
    Green c D.g D.field D.slab J A false → ∀ (V : SeedMasterMove P hχ hz (A-R))
      (ξ : Four → Four),
    let y := movePoints D.g D.field (A-R) ξ
    seedMasterRegularSphere D y a →
    (∀ n : Angle, ContDiffAt ℝ 2 ξ (radialMap D.q a n.val)) →
    (∀ᶠ p in 𝓝 a, ∀ n : Angle,
      let q := radialMap D.q p n.val
      let t := polarFrame D.q p n.val (0,1) 0
      metricPair (y.1 q) t t = 0 ∧
        (∀ i, Canonical.Null.tangentMix D y.1 p n.val (0,1) i = 0) ∧
        (Canonical.Null.tangentBlock D y.1 p n.val).trace = 0) →
    ∀ (H : Harmonics) (j : ModeIndex), j.type ≠ .odd →
      V.wave true H j a = seedMasterBondiWave P hχ hz true H y j a := by
  intro D L a haLow J R A hR hA V ξ y hy hξ hyBondi H j hj
  let v := movePoints D.g D.field (A-R) V.ξ
  let W := v - y
  let η := V.ξ - ξ
  have ha : a ∈ D.patch := L.patch hχ hz haLow
  have hn (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hV : seedMasterRegularSphere D v a := regularSphere_move hR hA V ha
  have hVξ (n : Angle) : ContDiffAt ℝ 2 V.ξ (radialMap D.q a n.val) :=
    V.gauge.1 a ha n.val (hn n) 2
  have hη (n : Angle) : ContDiffAt ℝ 2 η (radialMap D.q a n.val) :=
    (hVξ n).sub (hξ n)
  have hLie (n : Angle) : ∀ᶠ q in 𝓝 (radialMap D.q a n.val),
      W.1 q = lie D.g η q ∧ W.2 q = fderiv ℝ D.field q (η q) := by
    have hm : (A-R).1 =ᶠ[𝓝 (radialMap D.q a n.val)] ((0 : Source) + (A-R)).1 := by
      rw [zero_add]
    have hf : (A-R).2 =ᶠ[𝓝 (radialMap D.q a n.val)] ((0 : Source) + (A-R)).2 := by
      rw [zero_add]
    simpa only [W, v, y, η, sub_zero] using
      move_difference_germ D (v := A-R) (w := A-R) (h := 0) (hVξ n) (hξ n) hm hf
  have hBondi : ∀ᶠ p in 𝓝 a, ∀ n : Angle,
      let q := radialMap D.q p n.val
      let t := polarFrame D.q p n.val (0,1) 0
      metricPair (W.1 q) t t = 0 ∧ (∀ i, tangentMix D W.1 p n.val (0,1) i = 0) ∧
        (tangentBlock D W.1 p n.val).trace = 0 := by
    filter_upwards [D.chart.1.mem_nhds ha, hyBondi] with p hp hpy n
    obtain ⟨hvR,hvMix,hvTrace⟩ := V.bondi p hp n.val (hn n)
    obtain ⟨hyR,hyMix,hyTrace⟩ := hpy n
    have hPair (q X Y : Four) : metricPair (W.1 q) X Y =
        metricPair (v.1 q) X Y - metricPair (y.1 q) X Y := by
      simp only [W, metricPair, Prod.fst_sub, Pi.sub_apply, Matrix.sub_apply, sub_mul,
        Finset.sum_sub_distrib]
    have hBlock : tangentBlock D W.1 p n.val =
        tangentBlock D v.1 p n.val - tangentBlock D y.1 p n.val := by
      ext i k
      exact hPair _ _ _
    refine ⟨?_, fun i => ?_, ?_⟩
    · rw [hPair,hvR,hyR,sub_zero]
    · unfold Canonical.Null.tangentMix at hvMix hyMix ⊢
      rw [hPair,hvMix i,hyMix i,sub_zero]
    · rw [hBlock,Matrix.trace_sub,hvTrace,hyTrace,sub_zero]
  have hNear := seedMasterLocalLie_of_germs D ha hη hLie hBondi
  have hZero : seedMasterBondiWave P hχ hz true H W j a = 0 := by
    refine P.seedMaster_localGaugeWave hχ hz true H j hj hNear (by simp)
      (fun _ _ => L.g_ne haLow) ?_
    intro _ hDegree
    by_cases hHigh : 2 ≤ j.degree
    · exact isUnit_iff_ne_zero.mpr (P.seedMaster_det_pos hχ hz
        (lt_of_lt_of_le (by norm_num : (2:ℝ) < 6) (seedMasterEven_angular_ge hHigh)) ha).ne'
    · rw [show angular j = 2 by norm_num [angular, show j.degree = 1 by omega]]
      exact L.det_unit haLow
  have hSub := (seedMasterBondiWave_sub P hχ hz true H j ha hV hy).self_of_nhds
  change seedMasterBondiWave P hχ hz true H W j a =
    seedMasterBondiWave P hχ hz true H v j a - seedMasterBondiWave P hχ hz true H y j a at hSub
  rw [hZero] at hSub
  rw [seedMasterBondiWave_move]
  exact sub_eq_zero.mp hSub.symm

end QG.Scalar.Measurements.Stations
