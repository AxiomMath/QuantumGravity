import QG.Scalar.Fields.Newton.Angular.HighLowStationary
import QG.Scalar.Laboratory.Newton.Densities.NewtonTestGradient

/-! The two weak factors in the physical shear corrections give quadratic decay. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory
open Geometry.Dirichlet (freeSpace einsteinStationary)
open QG.Scalar.Geometry (phaseGradient_exists)
open private coordinateGradient coordinateGradient_analytic coordinateGradient_vacuum
  correctedGradient inverseShear inverseShear_analytic shear shearAdjoint shearAdjoint_pair
  weakPair_symmetric from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private low_linear_bound from QG.Scalar.Fields.Newton.Angular.HighLowMonomial

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- The uncut physical gradient has a quadratic bound when tested against
any positively dilated direction, with one radius for all dilation scales. -/
theorem high_low_physical (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ z : ↥freeSpace, ‖z‖ ≤ r →
      ∀ {s : ℝ} (hs : 0 < s) (v : ↥freeSpace),
        |trialWeakPhasePair ((trialEinsteinPhysicalGradient c).gradient z) v| ≤
          C * ‖z‖ ^ 2 * ‖newtonPhaseDilation hs v‖ := by
  let G := Classical.choice (phaseGradient_exists (einsteinStationary c))
  let q := inverseShear c
  let p := coordinateGradient G ∘ q
  obtain ⟨r, C, hr, hC, stationary⟩ := high_low_stationary G
  obtain ⟨K, hK, shearBound⟩ := newton_scaled_shear c
  have hq₀ : q 0 = 0 := by simp [q, inverseShear]
  have hp₀ : p 0 = 0 := by simp [p, hq₀, coordinateGradient_vacuum]
  have hq : AnalyticAt ℝ q 0 := inverseShear_analytic c
  have hp : AnalyticAt ℝ p 0 := (coordinateGradient_analytic G).comp_of_eq hq hq₀
  obtain ⟨M, hM, hqBound⟩ := low_linear_bound hq.differentiableAt hq₀
  obtain ⟨P, hP, hpBound⟩ := low_linear_bound hp.differentiableAt hp₀
  have hNear : ∀ᶠ z : E in 𝓝 0, ‖q z‖ < r ∧ ‖q z‖ ≤ M * ‖z‖ ∧ ‖p z‖ ≤ P * ‖z‖ :=
    (hq.continuousAt.norm.eventually (gt_mem_nhds (by simpa only [hq₀, norm_zero] using hr))).and
      (hqBound.and hpBound)
  obtain ⟨δ, hδ, inside⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  let W := ‖weakHilbert‖
  have hW : 0 ≤ W := norm_nonneg weakHilbert
  let Cstat := C * M ^ 2
  let Cshear := K * W ^ 2
  let Cadj := K * W ^ 2 * P
  refine ⟨δ/2, Cstat + Cshear + Cadj, half_pos hδ,
    by dsimp only [Cstat, Cshear, Cadj]; positivity, ?_⟩
  intro z hz s hs v
  have hzδ : z ∈ Metric.ball (0 : E) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.trans_lt (half_lt_self hδ)
  obtain ⟨hqz, hqSize, hpSize⟩ := inside z hzδ
  let t := ‖z‖
  let n := ‖newtonPhaseDilation hs v‖
  have ht : 0 ≤ t := norm_nonneg _
  have hn : 0 ≤ n := norm_nonneg _
  have hWeakZ : weakNorm z ≤ W * t := weakHilbert.le_opNorm z
  have hWeakP : weakNorm (p z) ≤ (W * P) * t := by
    rw [mul_assoc]
    exact (weakHilbert.le_opNorm (p z)).trans (mul_le_mul_of_nonneg_left hpSize hW)
  have hStationary : |trialWeakPhasePair (p z - q z) v| ≤ Cstat * t ^ 2 * n := calc
    _ ≤ C * ‖q z‖ ^ 2 * n := stationary (q z) hqz.le hs v
    _ ≤ C * (M * t) ^ 2 * n := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqSize 2) hC.le) hn
    _ = _ := by dsimp only [Cstat]; ring
  have hAdjoint : |trialWeakPhasePair (shearAdjoint c z (p z)) v| ≤ Cadj * t ^ 2 * n := by
    rw [shearAdjoint_pair]
    calc
      _ ≤ K * (n * weakNorm z * weakNorm (p z)) := (shearBound hs z (p z) v).1
      _ ≤ K * (n * (W * t) * ((W * P) * t)) := mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hWeakZ hn) hWeakP
          (weakNorm_nonneg _) (mul_nonneg hn (mul_nonneg hW ht))) hK.le
      _ = _ := by dsimp only [Cadj]; ring
  have hSquare : |trialWeakPhasePair (shear c z z) v| ≤ Cshear * t ^ 2 * n := by
    rw [weakPair_symmetric]
    calc
      _ ≤ K * (n * weakNorm z ^ 2) := (shearBound hs z (p z) v).2
      _ ≤ K * (n * (W * t) ^ 2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (weakNorm_nonneg _) hWeakZ 2) hn) hK.le
      _ = _ := by dsimp only [Cshear]; ring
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
    _ ≤ Cstat * t ^ 2 * n + Cshear * t ^ 2 * n + Cadj * t ^ 2 * n :=
      add_le_add (add_le_add hStationary hSquare) hAdjoint
    _ = _ := by dsimp only [t, n]; ring

end QG.Scalar.Fields
