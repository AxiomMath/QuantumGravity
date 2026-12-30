import QG.Scalar.Measurements.Stations.Variation.StationLiftCut

/-! Radial cost of a single annular test for the momentum slot. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def stationMomentumMode (K : ℝ → ℝ) (g : ℝ → ℝ) (m : ModeIndex) (r : ℝ) : ℝ :=
  K r * g r * Real.sqrt (angular m/(angular m-2)) / angular m

theorem stationMomentum_mode {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R)
    (K : ℝ → ℝ) (hK : ∀ r ∈ Icc 0 b,
      ContDiffAt ℝ 1 K r ∧ |K r| ≤ R ∧ |deriv K r| ≤ R)
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Ioo 0 b)
    (m : ModeIndex) (hm : m.type = .odd) :
    let a := stationMomentumMode K g m
    ContDiff ℝ 1 a ∧ tsupport a ⊆ Ioo 0 b ∧
    (∫ r in (0:ℝ)..b,
      r^2 * angular m * ((a r)^2 + 2 * (deriv a r)^2) +
        20 * (angular m)^2 * (a r)^2) ≤
      100 * b^2 * R^2 * (∫ r in (0:ℝ)..b, (deriv g r)^2 +
        (1 + angular m / r^2) * (g r)^2) / (1+(m.degree:ℝ))^2 := by
  intro a
  let A := angular m
  let d := (1+(m.degree:ℝ))^2
  let c := Real.sqrt (A/(A-2)) / A
  have hValue (r : ℝ) : a r = (K r * g r) * c := by
    dsimp [a, stationMomentumMode, c, A]
    ring
  have hOff {r : ℝ} (hr : r ∉ tsupport g) : a =ᶠ[𝓝 r] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hr] with s hs'
    simp only [hValue, hs', Pi.zero_apply, mul_zero, zero_mul]
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
  have ha : ContDiff ℝ 1 a := by
    apply contDiff_iff_contDiffAt.mpr
    intro r
    by_cases hr : r ∈ tsupport g
    · rw [show a = fun s => (K s * g s) * c from funext hValue]
      exact (((hK r (Ioo_subset_Icc_self (hs hr))).1).mul hg₁.contDiffAt).mul contDiffAt_const
    · exact contDiffAt_const.congr_of_eventuallyEq (hOff hr)
  have haSupport : tsupport a ⊆ Ioo 0 b := fun _ hr =>
    hs (by by_contra hn; exact (notMem_tsupport_iff_eventuallyEq.mpr (hOff hn)) hr)
  refine ⟨ha, haSupport, ?_⟩
  have hDerivative (r : ℝ) (hr : r ∈ Icc 0 b) :
      deriv a r = (deriv K r * g r + K r * deriv g r) * c := by
    rw [show a = fun s => (K s * g s) * c from funext hValue]
    have hk := ((hK r hr).1.differentiableAt one_ne_zero).hasDerivAt
    have hg' := (hg₁.differentiable one_ne_zero r).hasDerivAt
    exact ((hk.mul hg').mul_const c).deriv
  have hDegree : (2 : ℝ) ≤ m.degree := by exact_mod_cast m.high (by simp [hm])
  have hDegreeSq : 4 ≤ (m.degree : ℝ)^2 := by
    nlinarith only [hDegree, sq_nonneg ((m.degree : ℝ)-2)]
  have hA : 0 < A := by unfold A angular; positivity
  have hGap : 0 < A-2 := by unfold A angular; nlinarith only [hDegree, hDegreeSq]
  have hd : 0 < d := by unfold d; positivity
  have hdGap : d ≤ 3*(A-2) := by unfold d A angular; nlinarith only [hDegree, hDegreeSq]
  have hdA : d ≤ 2*A := by unfold d A angular; nlinarith only [hDegreeSq]
  have hRatio : A/(A-2) ≤ 2 :=
    (div_le_iff₀ hGap).mpr (by unfold A angular; nlinarith only [hDegree, hDegreeSq])
  have hc : c^2 = (A/(A-2))/A^2 := by
    unfold c
    rw [div_pow, Real.sq_sqrt (div_nonneg hA.le hGap.le)]
  have hRadial : d*A*c^2 ≤ 3 := by
    rw [hc, show d*A*(A/(A-2)/A^2) = d/(A-2) by field_simp [hA.ne', hGap.ne']]
    exact (div_le_iff₀ hGap).mpr hdGap
  have hAngular : d*A^2*c^2 ≤ 4*A := by
    rw [hc, show d*A^2*(A/(A-2)/A^2) = d*(A/(A-2)) by field_simp [hA.ne', hGap.ne']]
    exact (mul_le_mul hdA hRatio (div_nonneg hA.le hGap.le) (by positivity)).trans_eq (by ring)
  let F (r : ℝ) := r^2*A*((a r)^2+2*(deriv a r)^2)+20*A^2*(a r)^2
  let E (r : ℝ) := (deriv g r)^2+(1+A/r^2)*(g r)^2
  let C := 100*b^2*R^2/d
  have hPoint (r : ℝ) (hr : r ∈ Ioo 0 b) : F r ≤ C * E r := by
    obtain ⟨_, hKval, hKderiv⟩ := hK r (Ioo_subset_Icc_self hr)
    have hKsq : (K r)^2 ≤ R^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg hR] using hKval)
    have hKdsq : (deriv K r)^2 ≤ R^2 :=
      sq_le_sq.mpr (by simpa only [abs_of_nonneg hR] using hKderiv)
    have hVal : (K r * g r)^2 ≤ R^2 * (g r)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hKsq (sq_nonneg _)
    have hDeriv : (deriv K r * g r + K r * deriv g r)^2 ≤
        2 * R^2 * ((g r)^2 + (deriv g r)^2) := by
      calc
        _ ≤ 2*((deriv K r * g r)^2 + (K r * deriv g r)^2) := by
          nlinarith only [sq_nonneg (deriv K r * g r - K r * deriv g r)]
        _ ≤ 2*(R^2*(g r)^2 + R^2*(deriv g r)^2) := by
          simp only [mul_pow]
          gcongr
        _ = _ := by ring
    have hrSq : r^2 ≤ b^2 :=
      sq_le_sq.mpr (by simpa only [abs_of_nonneg hr.1.le, abs_of_nonneg hb.le] using hr.2.le)
    have hRadBound : r^2*(d*A*c^2) ≤ 3*b^2 :=
      (mul_le_mul hrSq hRadial (by positivity) (sq_nonneg b)).trans_eq (mul_comm _ _)
    have hScale : A ≤ b^2*(A/r^2) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ (sq_pos_of_pos hr.1)).mpr
        (by simpa only [mul_comm A (r^2)] using mul_le_mul_of_nonneg_right hrSq hA.le)
    have hAngBound : d*A^2*c^2 ≤ 4*(b^2*(A/r^2)) :=
      hAngular.trans (mul_le_mul_of_nonneg_left hScale (by norm_num))
    have hBound : d * F r ≤ (100*b^2*R^2) * E r := by
      calc
        _ = (r^2*(d*A*c^2))*((K r*g r)^2 + 2*(deriv K r*g r + K r*deriv g r)^2) +
            (20*(d*A^2*c^2))*(K r*g r)^2 := by
          unfold F
          rw [hValue r, hDerivative r (Ioo_subset_Icc_self hr)]
          ring
        _ ≤ (3*b^2)*(R^2*(g r)^2 + 2*(2*R^2*((g r)^2+(deriv g r)^2))) +
            (20*(4*(b^2*(A/r^2))))*(R^2*(g r)^2) := by
          gcongr
        _ ≤ _ := by
          unfold E
          nlinarith only [show 0 ≤ b^2*R^2*(g r)^2 by positivity,
            show 0 ≤ b^2*R^2*(deriv g r)^2 by positivity,
            show 0 ≤ b^2*R^2*(A/r^2)*(g r)^2 by positivity]
    calc
      F r ≤ (100*b^2*R^2*E r)/d := (le_div_iff₀ hd).mpr (by simpa only [mul_comm (F r)] using hBound)
      _ = C * E r := by unfold C; ring
  have hF : Continuous F :=
    (((continuous_id.pow 2).mul continuous_const).mul
      ((ha.continuous.pow 2).add (continuous_const.mul (ha.continuous_deriv_one.pow 2)))).add
      (continuous_const.mul (ha.continuous.pow 2))
  have hWeighted : Continuous (fun r => (1+A/r^2)*(g r)^2) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    by_cases hr : r = 0
    · subst r
      have hZero : g =ᶠ[𝓝 (0:ℝ)] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => (hs h).1.false)
      have hEq : (fun r => (1+A/r^2)*(g r)^2) =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
        filter_upwards [hZero] with s hs'
        simp only [hs', Pi.zero_apply, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero]
      exact continuousAt_const.congr hEq.symm
    · exact (continuousAt_const.add (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero _ hr))).mul (hg.continuous.continuousAt.pow 2)
  have hE : Continuous E := (hg₁.continuous_deriv_one.pow 2).add hWeighted
  change (∫ r in (0:ℝ)..b, F r) ≤ 100*b^2*R^2*(∫ r in (0:ℝ)..b, E r)/d
  simp_rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
  calc
    _ ≤ ∫ r in Ioo 0 b, C * E r :=
      setIntegral_mono_on (hF.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((continuous_const.mul hE).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        measurableSet_Ioo hPoint
    _ = _ := by rw [integral_const_mul]; unfold C; ring

end QG.Scalar.Measurements.Stations
