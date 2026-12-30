import QG.Scalar.Measurements.Stations.Variation.StationChangeParts

/-! Subtract the two radial identities on the same initial cut. -/

open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationChange_subtract {b c : ℝ} (hb : 0 < b)
    {A B q T M f g : ℝ → ℝ}
    (hA : ∀ r ∈ Icc 0 b, ContDiffAt ℝ 1 A r ∧ 0 < A r)
    (hB : ∀ r ∈ Icc 0 b, ContDiffAt ℝ 1 B r ∧ 0 < B r)
    (hq : ∀ r ∈ Icc 0 b, ContDiffAt ℝ 1 q r)
    (ht : Continuous T) (hm : Continuous M)
    (hf : ContinuousOn f (Icc 0 b)) (hg : ContinuousOn g (Icc 0 b)) (hend : q b = 0)
    (he : ∀ r ∈ Ioo 0 b, DifferentiableAt ℝ (fun s => T s / (A s)^2) r ∧
      f r = -c * (M r / A r - r * A r * deriv (fun s => T s / (A s)^2) r))
    (he' : ∀ r ∈ Ioo 0 b, DifferentiableAt ℝ (fun s => T s / (B s)^2) r ∧
      g r = -c * (M r / B r - r * B r * deriv (fun s => T s / (B s)^2) r)) :
    let u := fun r => (A r)⁻¹ - (B r)⁻¹
    let v := fun r => deriv A r / (A r)^2 - deriv B r / (B r)^2
    let F := fun r => M r * (u r * q r) +
      T r * (u r * (q r + r * deriv q r) + v r * (r * q r))
    IntegrableOn F (Ioc 0 b) ∧
      (∫ r in (0:ℝ)..b, (f r - g r) * q r) = -c * ∫ r in (0:ℝ)..b, F r := by
  intro u v F
  let W (K : ℝ → ℝ) (r : ℝ) := M r * ((K r)⁻¹ * q r) +
    T r * ((K r)⁻¹ * (q r + r * deriv q r) + deriv K r / (K r)^2 * (r * q r))
  have hqCont : ContinuousOn q (Icc 0 b) := fun r hr =>
    (hq r hr).continuousAt.continuousWithinAt
  have hqDeriv : ContinuousOn (deriv q) (Icc 0 b) := fun r hr =>
    ((hq r hr).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hW (K : ℝ → ℝ) (hK : ∀ r ∈ Icc 0 b, ContDiffAt ℝ 1 K r ∧ 0 < K r) :
      ContinuousOn (W K) (Icc 0 b) := by
    have hKCont : ContinuousOn K (Icc 0 b) := fun r hr =>
      (hK r hr).1.continuousAt.continuousWithinAt
    have hKDeriv : ContinuousOn (deriv K) (Icc 0 b) := fun r hr =>
      ((hK r hr).1.derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
    have hKInv := hKCont.inv₀ fun r hr => (hK r hr).2.ne'
    have hKRatio : ContinuousOn (fun r => deriv K r / (K r)^2) (Icc 0 b) :=
      hKDeriv.div (hKCont.pow 2) fun r hr => pow_ne_zero 2 (hK r hr).2.ne'
    exact (hm.continuousOn.mul (hKInv.mul hqCont)).add (ht.continuousOn.mul
      ((hKInv.mul (hqCont.add (continuous_id.continuousOn.mul hqDeriv))).add
        (hKRatio.mul (continuous_id.continuousOn.mul hqCont))))
  have hDifference : F = fun r => W A r - W B r := by
    funext r
    dsimp only [F,u,v,W]
    ring
  have hAInt : IntervalIntegrable (W A) volume 0 b := (hW A hA).intervalIntegrable_of_Icc hb.le
  have hBInt : IntervalIntegrable (W B) volume 0 b := (hW B hB).intervalIntegrable_of_Icc hb.le
  constructor
  · rw [hDifference]
    exact (hAInt.sub hBInt).1
  have hfInt : IntervalIntegrable (fun r => f r * q r) volume 0 b :=
    (hf.mul hqCont).intervalIntegrable_of_Icc hb.le
  have hgInt : IntervalIntegrable (fun r => g r * q r) volume 0 b :=
    (hg.mul hqCont).intervalIntegrable_of_Icc hb.le
  have hPartsA : (∫ r in (0:ℝ)..b, f r * q r) = -c * ∫ r in (0:ℝ)..b, W A r :=
    stationChange_parts hb hA hq ht.continuousOn hm.continuousOn hf hend
      (fun r hr => (he r hr).1) (fun r hr => (he r hr).2)
  have hPartsB : (∫ r in (0:ℝ)..b, g r * q r) = -c * ∫ r in (0:ℝ)..b, W B r :=
    stationChange_parts hb hB hq ht.continuousOn hm.continuousOn hg hend
      (fun r hr => (he' r hr).1) (fun r hr => (he' r hr).2)
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub hfInt hgInt, hPartsA, hPartsB, hDifference,
    intervalIntegral.integral_sub hAInt hBInt]
  ring

end QG.Scalar.Measurements.Stations
