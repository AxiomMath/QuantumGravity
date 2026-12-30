import QG.Scalar.Geometry.Radial.Mesh.RadialMeshScreenDerivative
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshWindowDerivatives

/-! A genuine smooth Fourier representative of every retained
windowed scalar and Cartesian tensor column. -/

noncomputable section
open Filter Set
open scoped Classical Topology ContDiff

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Barriers QG.Boson.TensorTests
open QG.ScalarModel.BH (Schedule)

open private localMode_on_band ambientLogCoordinates from QG.Scalar.Geometry.Radial.Mesh.RadialMeshInstallation
open private radialMeshNonzero from QG.Scalar.Geometry.Radial.Mesh.RadialMeshLocalModes
open private retainedIndex momentumMeshWindow momentumMeshWindow_supported
  from QG.Scalar.Geometry.Radial.Mesh.RadialMeshRetainedWindows

set_option maxHeartbeats 700000
set_option synthInstance.maxSize 2048

private def nativeModeProfile (m : ℤ) (q : RadialMeshIndex) (k : Space3) : ℂ :=
  (logMeshWindow m (radialMeshLog ‖k‖) : ℂ) *
    ((Real.sqrt (2 * Real.log 2 * ‖k‖ ^ 3))⁻¹ : ℝ) *
    (modes.Y q.2.1 q.2.2 (‖k‖⁻¹ • k) : ℂ) *
    fourier q.1 (radialMeshLog ‖k‖ : AddCircle (2 : ℝ))

/-- This expression uses the log-density factor, the physical unit
direction and the same phase in every retained chart. -/
theorem nativeRadialMeshWindowMode_scalar_formula {s : Schedule} {j : ℕ}
    (q : Fin (nativeRadialMeshWindows s j).count × (nativeRadialMeshWindows s j).Cutoff)
    (k : Space3) :
    (nativeRadialMeshWindows s j).mode q k sc = nativeModeProfile (retainedIndex s j q.1).val q.2.val k := by
  let m := (retainedIndex s j q.1).val
  let a := (m : ℝ) / 2 - 1
  let : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  change (if sc = sc then momentumMeshWindow m k • radialMeshLocalMode 2 a q.2.val k else 0) = _
  simp only [ite_true]
  by_cases hK : k ∈ radialMeshBand a 2
  · have hk : k ≠ 0 := norm_pos_iff.mp ((radialMeshRadius_pos a).trans hK.1)
    rw [localMode_on_band _ hK, momentumMeshWindow, ite_eq_right hk]
    let x : radialMeshBand a 2 := ⟨k, hK⟩
    change logMeshWindow m (radialMeshLog ‖k‖) •
      ((Real.sqrt (2 * Real.log 2 * ‖k‖ ^ 3))⁻¹ •
        radialMeshProductMode q.2.val (ambientLogCoordinates 2 (radialMeshNonzero x))) = _
    simp only [nativeModeProfile, radialMeshProductMode, ContinuousMap.coe_mk, ambientLogCoordinates,
      solidHarmonic_apply, homeomorphUnitSphereProd_apply_fst_coe, radialMeshNonzero,
      Complex.real_smul, mul_assoc]
    rfl
  · rw [radialMeshLocalMode_zero _ hK, smul_zero]
    by_cases hk : k = 0
    · subst k
      simp [nativeModeProfile]
    · have hw := momentumMeshWindow_supported m k hK
      rw [momentumMeshWindow, ite_eq_right hk] at hw
      change 0 = nativeModeProfile m q.2.val k
      simp [nativeModeProfile, hw]

private theorem nativeModeProfile_contDiffAt (m : ℤ) (q : RadialMeshIndex) {k : Space3}
    (hk : k ≠ 0) : ContDiffAt ℝ ∞ (nativeModeProfile m q) k := by
  have hp : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hNorm : ContDiffAt ℝ ∞ (fun k : Space3 => ‖k‖) k := contDiffAt_norm ℝ hk
  have hLog : ContDiffAt ℝ ∞ (fun k : Space3 => radialMeshLog ‖k‖) k := by
    change ContDiffAt ℝ ∞ (fun k : Space3 => Real.log ‖k‖ / Real.log 2) k
    exact (hNorm.log hp.ne').div_const _
  have hχ := (logMeshWindow_smooth m).contDiffAt.comp k hLog
  have hW : ContDiffAt ℝ ∞ (fun k : Space3 => (Real.sqrt (2 * Real.log 2 * ‖k‖ ^ 3))⁻¹) k := by
    have hpos : 0 < 2 * Real.log 2 * ‖k‖ ^ 3 := by positivity
    exact (((hNorm.pow 3).const_smul (2 * Real.log 2)).sqrt hpos.ne').inv (Real.sqrt_pos.mpr hpos).ne'
  have hDir : ContDiffAt ℝ ∞ (fun k : Space3 => ‖k‖⁻¹ • k) k :=
    (hNorm.inv hp.ne').smul contDiffAt_id
  have hYfull : ContDiff ℝ ∞ (modes.Y q.2.1 q.2.2) :=
    contDiff_infty.mpr (modes.smooth q.2.1 q.2.2)
  have hY := hYfull.contDiffAt.comp k hDir
  have hFourier : ContDiffAt ℝ ∞ (fun k : Space3 => fourier q.1 (radialMeshLog ‖k‖ : AddCircle (2 : ℝ))) k := by
    simp_rw [fourier_coe_apply]
    have hLogC : ContDiffAt ℝ ∞ (fun k : Space3 => (radialMeshLog ‖k‖ : ℂ)) k :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp k hLog
    exact Complex.contDiff_exp.contDiffAt.comp k
      ((contDiffAt_const.mul hLogC).div_const _)
  have ofR : ContDiff ℝ ∞ (fun y : ℝ => (y : ℂ)) := Complex.ofRealCLM.contDiff
  exact (((ofR.contDiffAt.comp k hχ).mul (ofR.contDiffAt.comp k hW)).mul
    (ofR.contDiffAt.comp k hY)).mul hFourier

theorem nativeRadialMeshWindowMode_scalar_smooth {s : Schedule} {j : ℕ}
    (q : Fin (nativeRadialMeshWindows s j).count × (nativeRadialMeshWindows s j).Cutoff) :
    ContDiff ℝ ∞ (fun k => (nativeRadialMeshWindows s j).mode q k sc) := by
  rw [contDiff_iff_contDiffAt]
  intro k
  by_cases hk : k = 0
  · subst k
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have hB := Metric.ball_mem_nhds (0 : Space3)
      (radialMeshRadius_pos ((nativeRadialMeshWindows s j).left q.1))
    filter_upwards [hB] with k hk
    have hN : ‖k‖ < radialMeshRadius ((nativeRadialMeshWindows s j).left q.1) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hk
    have hZ := (nativeRadialMeshWindows s j).supported q.1 k fun h => h.1.not_gt hN
    simp [RadialMeshWindows.mode, radialMeshWindowMode, hZ]
  · simp_rw [nativeRadialMeshWindowMode_scalar_formula]
    exact nativeModeProfile_contDiffAt _ _ hk

/-- Consequently the Gram stage maps arbitrary input amplitudes to
smooth physical Fourier functions. -/
theorem nativeRadialMeshTTMode_smooth {s : Schedule} {j : ℕ}
    (q : NativeRadialMeshTTIndex s j) (a : Component) :
    ContDiff ℝ ∞ (fun k => nativeRadialMeshTTMode q k a) := by
  rw [contDiff_iff_contDiffAt]
  intro k
  by_cases hk : k = 0
  · subst k
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have hB := Metric.ball_mem_nhds (0 : Space3)
      (radialMeshRadius_pos ((nativeRadialMeshWindows s j).left q.1.1))
    filter_upwards [hB] with k hk
    have hN : ‖k‖ < radialMeshRadius ((nativeRadialMeshWindows s j).left q.1.1) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hk
    have hZ := (nativeRadialMeshWindows s j).supported q.1.1 k fun h => h.1.not_gt hN
    simp [nativeRadialMeshTTMode, RadialMeshWindows.mode, radialMeshWindowMode, hZ]
  · simp_rw [nativeRadialMeshTTMode_screenCoordinate]
    exact (nativeRadialMeshWindowMode_scalar_smooth q.1).contDiffAt.mul
      (contDiffAt_screenCoordinate (.inl q.2) a hk)

end QG.Scalar.Geometry
