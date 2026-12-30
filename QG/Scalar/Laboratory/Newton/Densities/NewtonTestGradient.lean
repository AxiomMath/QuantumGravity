import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledShear

/-! The scaled direction estimate persists after the canonical inverse
shear and subtraction of the free gradient. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering
open Geometry.Dirichlet (freeSpace PhaseGradient einsteinStationary)
open QG.Scalar.Geometry (phaseGradient_exists)
open private coordinateGradient coordinateGradient_analytic coordinateGradient_vacuum
  correctedGradient inverseShear inverseShear_analytic shear shearAdjoint shearAdjoint_pair
  weakPair_symmetric from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private abbrev E := ↥freeSpace

/-- A stationary gradient estimate on all dilated test directions
implies the same estimate for the physical interaction gradient. -/
theorem newton_test_gradient (c : Constants)
    (h : ∀ G : PhaseGradient (einsteinStationary c), ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (z : E), ‖z‖ ≤ r → ∀ {s : ℝ} (hs : 0 < s) (v : E),
        |trialWeakPhasePair (coordinateGradient G z - z) v| ≤ C * ‖newtonPhaseDilation hs v‖) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (z : E), ‖z‖ ≤ r → ∀ {s : ℝ} (hs : 0 < s) (v : E),
        |trialWeakPhasePair ((trialEinsteinPhysicalGradient c).gradient z) v| ≤
          C * ‖newtonPhaseDilation hs v‖ := by
  let G := Classical.choice (phaseGradient_exists (einsteinStationary c))
  let q := inverseShear c
  let p := coordinateGradient G ∘ q
  obtain ⟨r, C, hr, hC, stationary⟩ := h G
  obtain ⟨K, hK, shearBound⟩ := newton_scaled_shear c
  have hq₀ : q 0 = 0 := by simp [q, inverseShear]
  have hp₀ : p 0 = 0 := by simp [p, hq₀, coordinateGradient_vacuum]
  have hq : ContinuousAt q 0 := (inverseShear_analytic c).continuousAt
  have hp : ContinuousAt p 0 :=
    (coordinateGradient_analytic G).continuousAt.comp_of_eq hq hq₀
  have hWeak (f : E → E) (hf : ContinuousAt f 0) (hf₀ : f 0 = 0) :
      ∀ᶠ z : E in 𝓝 0, weakNorm (f z) < 1 := by
    have hc : ContinuousAt (fun z => weakNorm (f z)) 0 :=
      (weakHilbert.continuous.continuousAt.comp hf).norm
    exact hc.eventually (gt_mem_nhds (by simp [hf₀, weakNorm]))
  have hNear : ∀ᶠ z : E in 𝓝 0, ‖q z‖ < r ∧ weakNorm z < 1 ∧ weakNorm (p z) < 1 :=
    (hq.norm.eventually (gt_mem_nhds (by simpa only [hq₀, norm_zero] using hr))).and
      ((hWeak id continuousAt_id rfl).and (hWeak p hp hp₀))
  obtain ⟨δ, hδ, inside⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  refine ⟨δ/2, C + 2*K, half_pos hδ, by positivity, ?_⟩
  intro z hz s hs v
  have hzδ : z ∈ Metric.ball (0 : E) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.trans_lt (half_lt_self hδ)
  obtain ⟨hqz, hzWeak, hpWeak⟩ := inside z hzδ
  let n := ‖newtonPhaseDilation hs v‖
  have hn : 0 ≤ n := norm_nonneg _
  have hStationary := stationary (q z) hqz.le hs v
  have hAdjoint : |trialWeakPhasePair (shearAdjoint c z (p z)) v| ≤ K * n := by
    rw [shearAdjoint_pair]
    apply (shearBound hs z (p z) v).1.trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hn hzWeak.le) (weakNorm_nonneg _)).trans
        (mul_le_of_le_one_right hn hpWeak.le)
  have hSquare : |trialWeakPhasePair (shear c z z) v| ≤ K * n := by
    rw [weakPair_symmetric]
    apply (shearBound hs z (p z) v).2.trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    have hSquareWeak : weakNorm z ^ 2 ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ (weakNorm_nonneg _) zero_le_one).mpr hzWeak.le
    exact mul_le_of_le_one_right hn hSquareWeak
  have hRep : (trialEinsteinPhysicalGradient c).gradient z =
      p z - q z - shear c z z - shearAdjoint c z (p z) := by
    unfold trialEinsteinPhysicalGradient correctedGradient
    change p z - shearAdjoint c z (p z) - z = _
    rw [show q z = z - shear c z z from rfl]
    abel
  rw [hRep]
  simp only [map_sub, sub_apply]
  calc
    _ ≤ |trialWeakPhasePair (p z - q z) v - trialWeakPhasePair (shear c z z) v| +
        |trialWeakPhasePair (shearAdjoint c z (p z)) v| := by
      rw [map_sub, sub_apply]
      exact abs_sub _ _
    _ ≤ (|trialWeakPhasePair (p z - q z) v| + |trialWeakPhasePair (shear c z z) v|) +
        |trialWeakPhasePair (shearAdjoint c z (p z)) v| :=
      add_le_add (abs_sub _ _) le_rfl
    _ ≤ (C * n + K * n) + K * n := add_le_add (add_le_add hStationary hSquare) hAdjoint
    _ = _ := by change _ = (C + 2*K) * n; ring

end QG.Scalar.Laboratory
