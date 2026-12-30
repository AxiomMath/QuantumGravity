import QG.Scalar.Measurements.Stations.Waves.StationWaveCurrent
import QG.Scalar.Measurements.Stations.Cells.StationCellTraceEnergy

/-! Comparison of characteristic flux with the whole-line trace energy. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Bound the characteristic flux by the degree-weighted energy of the compact trace. -/
theorem stationWaveTraceCost (W Y : ℝ × ℝ → ℝ) (F : Profile) (m : ModeIndex)
    {B R : ℝ} (hB : 1 ≤ B) (hR : 0 < R)
    (hW : ∀ x ∈ Ioc 0 R, ContinuousAt (fun x => W (R-x,x)) x)
    (hY : ∀ x ∈ Ioc 0 R, DifferentiableAt ℝ Y (R-x,x))
    (hTrace : ∀ x ∈ Ioc 0 R, Y (R-x,x) = F m x)
    (hF : ContDiff ℝ ∞ (F m)) (hc : HasCompactSupport (F m))
    (hs : tsupport (F m) ⊆ Ioi 0)
    (hUpper : ∀ x ∈ tsupport (F m), x ≤ R → W (R-x,x) ≤ B*(1+(m.degree:ℝ))^2) :
    let f := fun r => stationWaveDensity W Y (R-r,r) + stationWaveFlux Y (R-r,r)
    IntervalIntegrable f volume 0 R ∧
      (∫ r in (0:ℝ)..R, f r) ≤ B * stationCellTraceEnergy F m := by
  intro f
  let w (x : ℝ) := W (R-x,x)
  let d := (1+(m.degree:ℝ))^2
  let g (x : ℝ) := (deriv (F m) x)^2 + w x * (F m x)^2
  let e (x : ℝ) := (deriv (F m) x)^2 + d * (F m x)^2
  have hTraceOpen : EqOn (fun x => Y (R-x,x)) (F m) (Ioo 0 R) :=
    fun x hx => hTrace x (Ioo_subset_Ioc_self hx)
  have hEq : EqOn f g (Ioo 0 R) := by
    intro x hx
    calc
      f x = (deriv (fun y => Y (R-y,y)) x)^2 + W (R-x,x) * (Y (R-x,x))^2 :=
        stationWaveCurrent_trace W R x (hY x (Ioo_subset_Ioc_self hx))
      _ = g x := by
        rw [hTraceOpen.deriv isOpen_Ioo hx,hTrace x (Ioo_subset_Ioc_self hx)]
  have hwF : ContinuousOn (fun x => w x * (F m x)^2) (Icc 0 R) := by
    intro x hxR
    apply ContinuousAt.continuousWithinAt
    by_cases hx : x ∈ tsupport (F m)
    · exact (hW x ⟨hs hx,hxR.2⟩).mul (hF.continuous.continuousAt.pow 2)
    · have hZero : ContinuousAt (fun _ : ℝ => (0:ℝ)) x := continuousAt_const
      refine hZero.congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change F m y = 0 at hy
      simp only [hy,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
  have hd : Continuous (fun x => (deriv (F m) x)^2) :=
    (hF.continuous_deriv (by simp)).pow 2
  have hg : IntervalIntegrable g volume 0 R := (hd.continuousOn.add hwF).intervalIntegrable_of_Icc hR.le
  have he : IntervalIntegrable e volume 0 R :=
    (hd.add (continuous_const.mul (hF.continuous.pow 2))).intervalIntegrable 0 R
  have hf : IntervalIntegrable f volume 0 R := by
    refine hg.congr_ae ?_
    rw [uIoc_of_le hR.le, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) R))] with x hx
    exact (hEq hx).symm
  have heSupport : Function.support e ⊆ tsupport (F m) := by
    intro x hx
    by_contra hxs
    have h0 : F m x = 0 := image_eq_zero_of_notMem_tsupport hxs
    have h1 : deriv (F m) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hxs (tsupport_deriv_subset h))
    exact hx (by simp [e,h0,h1])
  refine ⟨hf, ?_⟩
  calc
    (∫ x in (0:ℝ)..R, f x) = ∫ x in (0:ℝ)..R, g x :=
      intervalIntegral.integral_congr_Ioo_of_le hR.le hEq
    _ ≤ ∫ x in (0:ℝ)..R, B * e x := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hR.le hg (he.const_mul B)
      intro x hxR
      have hDeriv : (deriv (F m) x)^2 ≤ B * (deriv (F m) x)^2 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hB (sq_nonneg (deriv (F m) x))
      have hValue : w x * (F m x)^2 ≤ (B*d) * (F m x)^2 := by
        by_cases hx : x ∈ tsupport (F m)
        · exact mul_le_mul_of_nonneg_right (hUpper x hx hxR.2.le) (sq_nonneg (F m x))
        · simp [image_eq_zero_of_notMem_tsupport hx]
      simpa only [g,e,mul_add,← mul_assoc] using add_le_add hDeriv hValue
    _ ≤ B * stationCellTraceEnergy F m := by
      have heInt : Integrable e :=
        (hd.add (continuous_const.mul (hF.continuous.pow 2))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hc heSupport)
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hR.le]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral heInt (Eventually.of_forall fun x => show 0 ≤ e x by
          unfold e d
          positivity)) (zero_le_one.trans hB)

end QG.Scalar.Measurements.Stations
