import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSelectedRimJet
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The literal compact radial source and its signed Newton determinant. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open ScalarModel ScalarModel.Null Canonical Canonical.Stations
open PilotGrazingChronologicalRank PilotGrazingSelectedRimJet
open NativePilotAdmission (PilotRadialADM PilotBondiFace)

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The radial profile of the prescribed completion, read on a unit ray. -/
def completionProfile (χ : Test) (r : ℝ) : ℝ := χ (r • axis 0)

private theorem norm_axis_zero : ‖(axis 0 : Space3)‖ = 1 := by simp [axis]

private theorem completionRay_isometry : Isometry (fun r : ℝ => r • axis 0) := by
  apply Isometry.of_dist_eq
  intro r s
  rw [dist_eq_norm, ← sub_smul, norm_smul, norm_axis_zero, mul_one, dist_eq_norm]

private theorem completionProfile_continuous (χ : Test) : Continuous (completionProfile χ) :=
  χ.continuous.comp completionRay_isometry.continuous

private theorem completionProfile_compact {χ : Test} (hχ : Completion χ) :
    HasCompactSupport (completionProfile χ) :=
  hχ.1.1.comp_isClosedEmbedding completionRay_isometry.isClosedEmbedding

/-- The same profile reads the completion at every point at that radius. -/
theorem completionProfile_radial {χ : Test} (hχ : Completion χ) (y : Space3) :
    completionProfile χ ‖y‖ = χ y := by
  apply hχ.1.2.2
  rw [norm_smul, norm_axis_zero, mul_one, Real.norm_of_nonneg (norm_nonneg y)]

/-- The original smooth completion is identically one on an open interval
about the radial centre. -/
theorem completionProfile_core {χ : Test} (hχ : Completion χ) :
    ∃ R > (0 : ℝ), ∀ r ∈ Ioo (-R) R, completionProfile χ r = 1 := by
  have hMap : Tendsto (fun r : ℝ => r • axis 0) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using
      (completionRay_isometry.continuous.continuousAt (x := (0 : ℝ))).tendsto
  have h : ∀ᶠ r : ℝ in 𝓝 0, completionProfile χ r = 1 := hMap.eventually hχ.2
  obtain ⟨R,hR,hCore⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨R,hR,fun r hr => hCore ?_⟩
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact hr

/-- The manuscript's Newton source at fixed strength-normalized shape. -/
def radialSource (χ : Test) (c r : ℝ) : ℝ :=
  (1 - c*r^2)^2 * (completionProfile χ r)^2

/-- The Newton source is read directly from the selected scalar seed. -/
theorem seed_radialSource {κ : Constants} {χ : Test} (hχ : Completion χ)
    {θ : Param} {z : Label} (hz : Seed κ χ θ z) (hx : 0 ≤ θ.1) (y : Space3) :
    (Real.pi * κ.G) * (z.2.2 y)^2 = θ.1 * radialSource χ θ.2 ‖y‖ := by
  have hG : 0 < Real.pi * κ.G := mul_pos Real.pi_pos κ.gravity
  rw [hz.2.2, radialSource, completionProfile_radial hχ, mul_pow, mul_pow,
    Real.sq_sqrt (div_nonneg hx hG.le)]
  field_simp [Real.pi_ne_zero, κ.gravity.ne']

/-- Cutoff moments for the radial Lebesgue integral. -/
def completionMoment (χ : Test) (n : ℕ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r^n * (completionProfile χ r)^2

private theorem completionMoment_integrable {χ : Test} (hχ : Completion χ) (n : ℕ) :
    Integrable (fun r => r^n * (completionProfile χ r)^2) := by
  have hCont := (continuous_id.pow n).mul ((completionProfile_continuous χ).pow 2)
  have hSupp := (completionProfile_compact hχ).mono
    (f' := fun r => r^n * (completionProfile χ r)^2) (by
      intro r hr
      change (_ ≠ 0) at hr ⊢
      exact fun hz => hr (by simp [hz]))
  exact hCont.integrable_of_hasCompactSupport hSupp

/-- The core gives strictly positive moments, including the cubic and
quintic moments that determine the central shape slope. -/
theorem completionMoment_pos {χ : Test} (hχ : Completion χ) (n : ℕ) :
    0 < completionMoment χ n := by
  unfold completionMoment
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r =>
      r^n * (completionProfile χ r)^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg (le_of_lt (show 0 < r from hr)) _) (sq_nonneg _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg
    (completionMoment_integrable hχ n).integrableOn]
  obtain ⟨R,hR,hCore⟩ := completionProfile_core hχ
  have hSub : Ioo (0 : ℝ) R ⊆ Function.support
      (fun r => r^n * (completionProfile χ r)^2) ∩ Ioi 0 := by
    intro r hr
    use ?_, hr.1
    have he := hCore r ⟨(neg_lt_zero.mpr hR).trans hr.1, hr.2⟩
    exact ne_of_gt (by rw [he]; positivity [hr.1] :
      0 < r^n * (completionProfile χ r)^2)
  exact (by simpa only [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos] using hR :
    0 < volume (Ioo (0 : ℝ) R)).trans_le (measure_mono hSub)

/-- The value of the literal radial Newton integral at the centre. -/
def newtonCentre (χ : Test) (c : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r * radialSource χ c r

/-- The signed derivative of the central Newton value in shape. -/
def newtonCentreShape (χ : Test) (c : ℝ) : ℝ :=
  -2 * completionMoment χ 3 + 2 * c * completionMoment χ 5

theorem newtonCentre_moments {χ : Test} (hχ : Completion χ) (c : ℝ) :
    newtonCentre χ c =
      completionMoment χ 1 - 2*c*completionMoment χ 3 + c^2*completionMoment χ 5 := by
  have he (r : ℝ) : r * radialSource χ c r =
      r^1 * (completionProfile χ r)^2 - (2*c) * (r^3 * (completionProfile χ r)^2) +
        c^2*(r^5 * (completionProfile χ r)^2) := by unfold radialSource; ring
  unfold newtonCentre completionMoment
  simp_rw [he]
  have h₁ := (completionMoment_integrable hχ 1).integrableOn (s := Ioi (0 : ℝ))
  have h₃ := ((completionMoment_integrable hχ 3).const_mul (2*c)).integrableOn (s := Ioi (0 : ℝ))
  have h₅ := ((completionMoment_integrable hχ 5).const_mul (c^2)).integrableOn (s := Ioi (0 : ℝ))
  have hAdd := integral_add (h₁.sub h₃) h₅
  simp only [Pi.sub_apply] at hAdd
  have hSub := integral_sub h₁ h₃
  rw [hAdd, hSub]
  simp only [integral_const_mul]

theorem newtonCentre_hasDerivAt {χ : Test} (hχ : Completion χ) (c : ℝ) :
    HasDerivAt (newtonCentre χ) (newtonCentreShape χ c) c := by
  rw [show newtonCentre χ = (fun c =>
    completionMoment χ 1 - 2*c*completionMoment χ 3 + c^2*completionMoment χ 5) from
      funext (newtonCentre_moments hχ)]
  convert ((hasDerivAt_const c (completionMoment χ 1)).sub
      (((hasDerivAt_id' c).const_mul 2).mul_const (completionMoment χ 3))).add
        (((hasDerivAt_id' c).pow 2).mul_const (completionMoment χ 5)) using 1
  unfold newtonCentreShape
  ring

private theorem radialSource_continuous (χ : Test) (c : ℝ) :
    Continuous (radialSource χ c) := by
  unfold radialSource
  exact ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).pow 2).mul
    ((completionProfile_continuous χ).pow 2)

private theorem radialSource_compact {χ : Test} (hχ : Completion χ) (c : ℝ) :
    HasCompactSupport (radialSource χ c) :=
  (completionProfile_compact hχ).mono (by
    intro r hr
    exact fun hz => hr (by simp [radialSource, hz]))

/-- The literal radial Newton shell integral at positive radii, with its
central value given by the same Newton kernel. -/
def radialNewton (χ : Test) (c r : ℝ) : ℝ :=
  if r = 0 then newtonCentre χ c else
    ∫ s in Ioi (0 : ℝ), min 1 (s/r) * (s * radialSource χ c s)

/-- The inner shell weight is (s/r), while every shell beyond (r)
contributes exactly its central value. -/
theorem radialNewton_shellSplit {χ : Test} (hχ : Completion χ) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    radialNewton χ c r =
      (∫ s in (0 : ℝ)..r, s^2 * radialSource χ c s) / r +
      ∫ s in Ioi r, s * radialSource χ c s := by
  let k (s : ℝ) := min 1 (s / r) * (s * radialSource χ c s)
  have hk : Integrable k := by
    have hC : Continuous k :=
      (continuous_const.min (continuous_id.div_const r)).mul
        (continuous_id.mul (radialSource_continuous χ c))
    have hS : HasCompactSupport k := (radialSource_compact hχ c).mono (by
      intro s hs
      exact fun hz => hs (by simp [k,hz]))
    exact hC.integrable_of_hasCompactSupport hS
  have hDis : Disjoint (Ioc (0 : ℝ) r) (Ioi r) := by
    exact disjoint_left.mpr (fun _ hs ht => (not_lt_of_ge hs.2) ht)
  have hIn : (∫ s in Ioc (0 : ℝ) r, k s) =
      ∫ s in Ioc (0 : ℝ) r, (s^2 * radialSource χ c s) / r := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only [k]
    rw [min_eq_right (by rw [div_le_iff₀ hr, one_mul]; exact hs.2)]
    ring
  have hOut : (∫ s in Ioi r, k s) = ∫ s in Ioi r, s * radialSource χ c s := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only [k]
    rw [min_eq_left (by rw [le_div_iff₀ hr, one_mul]; exact (le_of_lt (show r < s from hs))),
      one_mul]
  rw [radialNewton, ite_eq_right hr.ne']
  change (∫ s in Ioi (0 : ℝ), k s) = _
  rw [← Ioc_union_Ioi_eq_Ioi hr.le, setIntegral_union hDis measurableSet_Ioi
    hk.integrableOn hk.integrableOn, hIn, hOut, intervalIntegral.integral_of_le hr.le,
    integral_div]

private theorem radialSource_weighted_integrable {χ : Test} (hχ : Completion χ)
    (c : ℝ) (n : ℕ) : Integrable (fun r => r^n * radialSource χ c r) := by
  have hc := (continuous_id.pow n).mul (radialSource_continuous χ c)
  refine hc.integrable_of_hasCompactSupport ((radialSource_compact hχ c).mono ?_)
  intro s hs
  exact fun hz => hs (by simp [hz])

/-- For a positive radius the Newton slope is minus the enclosed source
divided by the sphere radius squared. -/
theorem radialNewton_hasDerivAt {χ : Test} (hχ : Completion χ) (c : ℝ)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialNewton χ c)
      (-(∫ s in (0 : ℝ)..r, s^2 * radialSource χ c s) / r^2) r := by
  let m (r : ℝ) := ∫ s in (0 : ℝ)..r, s^2 * radialSource χ c s
  let j (r : ℝ) := ∫ s in (0 : ℝ)..r, s * radialSource χ c s
  have hM := (continuous_id.pow 2).mul (radialSource_continuous χ c)
  have hJ := continuous_id.mul (radialSource_continuous χ c)
  have dm : HasDerivAt m (r^2 * radialSource χ c r) r :=
    intervalIntegral.integral_hasDerivAt_right (hM.intervalIntegrable _ _)
      hM.aestronglyMeasurable.stronglyMeasurableAtFilter hM.continuousAt
  have dj : HasDerivAt j (r * radialSource χ c r) r :=
    intervalIntegral.integral_hasDerivAt_right (hJ.intervalIntegrable _ _)
      hJ.aestronglyMeasurable.stronglyMeasurableAtFilter hJ.continuousAt
  have he : radialNewton χ c =ᶠ[𝓝 r] fun a => m a / a + (newtonCentre χ c - j a) := by
    filter_upwards [Ioi_mem_nhds hr] with a ha
    have hi : IntegrableOn (fun s : ℝ => s * radialSource χ c s) (Ioi 0) := by
      simpa only [pow_one] using (radialSource_weighted_integrable hχ c 1).integrableOn
    have hTail := intervalIntegral.integral_Ioi_sub_Ioi hi (le_of_lt (show 0 < a from ha))
    change newtonCentre χ c - _ = j a at hTail
    rw [radialNewton_shellSplit hχ c ha]
    change m a / a + _ = _
    linarith only [hTail]
  have hd := (dm.div (hasDerivAt_id' r) hr.ne').add (dj.const_sub (newtonCentre χ c))
  refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
  change (r^2 * radialSource χ c r * r - m r * 1) / r^2 +
    -(r * radialSource χ c r) = -m r / r^2
  field_simp [hr.ne']
  ring

/-- The literal Newton integral solves the radial Poisson flux equation
((r^2 A_r)'=-r^2 F) at every positive radius. -/
theorem radialNewton_poisson {χ : Test} (hχ : Completion χ) (c : ℝ)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun b => b^2 * deriv (radialNewton χ c) b)
      (-(r^2 * radialSource χ c r)) r := by
  let m (r : ℝ) := ∫ s in (0 : ℝ)..r, s^2 * radialSource χ c s
  have hM := (continuous_id.pow 2).mul (radialSource_continuous χ c)
  have dm : HasDerivAt m (r^2 * radialSource χ c r) r :=
    intervalIntegral.integral_hasDerivAt_right (hM.intervalIntegrable _ _)
      hM.aestronglyMeasurable.stronglyMeasurableAtFilter hM.continuousAt
  apply dm.neg.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  change s^2 * deriv (radialNewton χ c) s = -m s
  rw [(radialNewton_hasDerivAt hχ c hs).deriv]
  change s^2 * (-m s / s^2) = -m s
  have hsne : s ≠ 0 := ne_of_gt (show 0 < s from hs)
  field_simp [hsne]

/-- At the radial end the integral decays with the original enclosed
source mass as the coefficient of (1/r). -/
theorem radialNewton_end {χ : Test} (hχ : Completion χ) (c : ℝ) :
    radialNewton χ c =ᶠ[atTop] fun r =>
      (∫ s in Ioi (0 : ℝ), s^2 * radialSource χ c s) / r := by
  obtain ⟨L,hL⟩ := (radialSource_compact hχ c).isBounded.subset_ball (0 : ℝ)
  filter_upwards [eventually_gt_atTop (max 0 L)] with r hr
  have hr0 : 0 < r := (le_max_left 0 L).trans_lt hr
  have hrL : L < r := (le_max_right 0 L).trans_lt hr
  rw [radialNewton, ite_eq_right hr0.ne', ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  by_cases h : radialSource χ c s = 0
  · simp [h]
  · have hb := hL (subset_tsupport _ h)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt (show 0 < s from hs))] at hb
    dsimp only
    rw [min_eq_right (by rw [div_le_iff₀ hr0,one_mul]; exact hb.le.trans hrL.le)]
    ring

theorem radialNewton_tendsto_zero {χ : Test} (hχ : Completion χ) (c : ℝ) :
    Tendsto (radialNewton χ c) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => (∫ s in Ioi (0 : ℝ), s^2 * radialSource χ c s) / r)
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0)).const_mul
        (∫ s in Ioi (0 : ℝ), s^2 * radialSource χ c s)
  exact h.congr' (radialNewton_end hχ c).symm

private theorem radialNewton_core_integral {χ : Test} {c b : ℝ} (hb : 0 ≤ b)
    (hCore : ∀ r ∈ Icc 0 b, completionProfile χ r = 1) (n : ℕ) :
    (∫ s in (0 : ℝ)..b, s^n * radialSource χ c s) =
      b^(n+1)/(n+1 : ℕ) - (2*c)*(b^(n+3)/(n+3 : ℕ)) + c^2*(b^(n+5)/(n+5 : ℕ)) := by
  have he : (∫ s in (0 : ℝ)..b, s^n * radialSource χ c s) =
      ∫ s in (0 : ℝ)..b, s^n - (2*c)*s^(n+2) + c^2*s^(n+4) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hb] at hs
    change s^n * radialSource χ c s = _
    rw [radialSource, hCore s hs]
    simp only [one_pow, mul_one, pow_add]
    ring
  rw [he]
  have h₀ : IntervalIntegrable (fun s : ℝ => s^n) volume 0 b :=
    (continuous_id.pow n).intervalIntegrable _ _
  have h₁ : IntervalIntegrable (fun s : ℝ => (2*c)*s^(n+2)) volume 0 b :=
    (continuous_const.mul (continuous_id.pow (n+2))).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun s : ℝ => c^2*s^(n+4)) volume 0 b :=
    (continuous_const.mul (continuous_id.pow (n+4))).intervalIntegrable _ _
  have hAdd := intervalIntegral.integral_add (h₀.sub h₁) h₂
  rw [hAdd, intervalIntegral.integral_sub h₀ h₁]
  simp only [intervalIntegral.integral_const_mul, integral_pow, Nat.cast_add,
    Nat.cast_one, zero_pow (Nat.succ_ne_zero _), sub_zero]
  norm_num
  ring

/-- The exact core polynomial comes from the prescribed radial Newton
integral, with its constant fixed by the full compact completion. -/
theorem radialNewton_core {χ : Test} (hχ : Completion χ) (c : ℝ) {b : ℝ}
    (hb : 0 < b) (hCore : ∀ r ∈ Icc 0 b, completionProfile χ r = 1) :
    radialNewton χ c b = newtonCentre χ c - b^2/6 + c*b^4/10 - c^2*b^6/42 := by
  have hInt : IntegrableOn (fun r : ℝ => r * radialSource χ c r) (Ioi 0) := by
    refine ((continuous_id.mul (radialSource_continuous χ c)).integrable_of_hasCompactSupport
      ((radialSource_compact hχ c).mono ?_)).integrableOn
    intro s hs
    exact fun hz => hs (by simp [hz])
  have hOut := intervalIntegral.integral_Ioi_sub_Ioi hInt hb.le
  change newtonCentre χ c - (∫ s in Ioi b, s * radialSource χ c s) =
    (∫ s in (0 : ℝ)..b, s * radialSource χ c s) at hOut
  rw [radialNewton_shellSplit hχ c hb,
    show (∫ s in Ioi b, s * radialSource χ c s) =
      newtonCentre χ c - (∫ s in (0 : ℝ)..b, s * radialSource χ c s) by linarith [hOut],
    radialNewton_core_integral hb.le hCore 2]
  have hOne : (∫ s in (0 : ℝ)..b, s * radialSource χ c s) =
      b^2/2 - (2*c)*(b^4/4) + c^2*(b^6/6) := by
    simpa using radialNewton_core_integral (c := c) hb.le hCore 1
  rw [hOne]
  field_simp [hb.ne']
  ring

/-- The prescribed Newton integral and its shape/radius jet have the
entries used by the grazing determinant on every positive core radius. -/
theorem radialNewton_core_jet {χ : Test} (hχ : Completion χ) {R b : ℝ} (hb : b ∈ Ioo 0 R)
    (hCore : ∀ r ∈ Ioo (-R) R, completionProfile χ r = 1) (c : ℝ) :
    let A := rimNewtonValue (newtonCentre χ c) (newtonCentreShape χ c) c b
    let W := rimNewtonRadial c b
    (radialNewton χ c b = A.1) ∧
    HasDerivAt (fun sh => radialNewton χ sh b) A.2 c ∧
    HasDerivAt (radialNewton χ c) W.1 b ∧
    HasDerivAt (fun sh => deriv (radialNewton χ sh) b) W.2 c := by
  have hC {r : ℝ} (hr : r ∈ Ioo 0 R) {y : ℝ} (hy : y ∈ Icc 0 r) :
      completionProfile χ y = 1 :=
    hCore y ⟨(neg_lt_zero.mpr (hr.1.trans hr.2)).trans_le hy.1,hy.2.trans_lt hr.2⟩
  have hv (sh : ℝ) {r : ℝ} (hr : r ∈ Ioo 0 R) :=
    radialNewton_core hχ sh hr.1 (fun _ hy => hC hr hy)
  have hShape : HasDerivAt (fun sh => radialNewton χ sh b)
      (newtonCentreShape χ c + b^4/10 - c*b^6/21) c := by
    have hd := ((((newtonCentre_hasDerivAt hχ c).sub_const (b^2/6)).add
      ((hasDerivAt_id' c).mul_const (b^4/10))).sub
        ((((hasDerivAt_id' c).pow 2).mul_const (b^6/42))))
    have hEq : (fun sh => radialNewton χ sh b) =ᶠ[𝓝 c]
        (fun sh => newtonCentre χ sh - b^2/6 + sh*(b^4/10) - sh^2*(b^6/42)) :=
      Eventually.of_forall (fun sh => by dsimp only; rw [hv sh hb]; ring)
    convert hd.congr_of_eventuallyEq hEq using 1
    ring
  have hRad (sh : ℝ) : HasDerivAt (radialNewton χ sh)
      (-b/3 + 2*sh*b^3/5 - sh^2*b^5/7) b := by
    have h0 := (hasDerivAt_const b (newtonCentre χ sh)).sub
      (((hasDerivAt_id' b).pow 2).div_const 6)
    have hd := (h0.add ((((hasDerivAt_id' b).pow 4).const_mul sh).div_const 10)).sub
      ((((hasDerivAt_id' b).pow 6).const_mul (sh^2)).div_const 42)
    have hEq : radialNewton χ sh =ᶠ[𝓝 b]
        (fun r => newtonCentre χ sh - r^2/6 + sh*r^4/10 - sh^2*r^6/42) :=
      by
        filter_upwards [isOpen_Ioo.mem_nhds hb] with r hr
        exact hv sh hr
    convert hd.congr_of_eventuallyEq hEq using 1
    ring
  have hCross : HasDerivAt (fun sh => deriv (radialNewton χ sh) b)
      (2*b^3/5 - 2*c*b^5/7) c := by
    have hd := (((hasDerivAt_id' c).mul_const (2*b^3/5)).const_add (-b/3)).sub
      (((hasDerivAt_id' c).pow 2).mul_const (b^5/7))
    have hEq : (fun sh => deriv (radialNewton χ sh) b) =ᶠ[𝓝 c]
        (fun sh => -b/3 + sh*(2*b^3/5) - sh^2*(b^5/7)) :=
      Eventually.of_forall (fun sh => by dsimp only; rw [(hRad sh).deriv]; ring)
    convert hd.congr_of_eventuallyEq hEq using 1
    ring
  exact ⟨hv c hb,hShape,hRad c,hCross⟩

/-- The moment condition on the largest permitted shape fixes the sign of
the linear-in-radius coefficient throughout the full shape range. -/
theorem newtonCentreShape_le {χ : Test} (hχ : Completion χ) {s c : ℝ}
    (hc : c ≤ s) (hSmall : s * completionMoment χ 5 ≤ completionMoment χ 3 / 2) :
    newtonCentreShape χ c ≤ -completionMoment χ 3 := by
  have hm := mul_le_mul_of_nonneg_right hc (completionMoment_pos hχ 5).le
  unfold newtonCentreShape
  linarith only [hm,hSmall]

private theorem newtonCentre_continuous {χ : Test} (hχ : Completion χ) :
    Continuous (newtonCentre χ) :=
  continuous_iff_continuousAt.mpr (fun c => (newtonCentre_hasDerivAt hχ c).continuousAt)

private theorem newtonCentreShape_continuous (χ : Test) : Continuous (newtonCentreShape χ) := by
  unfold newtonCentreShape
  fun_prop

/-- The cubic remainder coefficient in the exact Newton determinant. -/
def newtonDetCubic (χ : Test) (c b : ℝ) : ℝ :=
  (rimNewtonValue (newtonCentre χ c) (newtonCentreShape χ c) c b).1 *
    (2/5 - 2*c*b^2/7) -
  newtonCentreShape χ c * (2*c/5 - c^2*b^2/7) -
  b^2 * (1/10 - c*b^2/21) * (-1/3 + 2*c*b^2/5 - c^2*b^4/7)

theorem newtonDet_factor (χ : Test) (c b : ℝ) :
    rimNewtonCoreDet (newtonCentre χ c) (newtonCentreShape χ c) c b =
      b * (newtonCentreShape χ c / 3) + b^3 * newtonDetCubic χ c b := by
  unfold newtonDetCubic rimNewtonCoreDet rimNewtonValue
  dsimp only
  ring

/-- One cubic coefficient bound on the compact shape-radius rectangle. -/
theorem newtonDetCubic_bound {χ : Test} (hχ : Completion χ) (s : ℝ) :
    ∃ K > (0 : ℝ), ∀ c ∈ Icc 0 s, ∀ b ∈ Icc 0 1, |newtonDetCubic χ c b| ≤ K := by
  have ha := newtonCentre_continuous hχ
  have hac := newtonCentreShape_continuous χ
  have hCont : Continuous (fun q : ℝ × ℝ => newtonDetCubic χ q.1 q.2) := by
    unfold newtonDetCubic rimNewtonValue
    dsimp only
    fun_prop
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hCont.continuousOn
  refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun sh hs b hb => ?_⟩
  simpa only [Real.norm_eq_abs] using
    (hK (sh,b) (show (sh,b) ∈ Icc 0 s ×ˢ Icc 0 1 from ⟨hs,hb⟩)).trans (le_max_right 1 K)

/-- A checkable radius condition for the same prior. A positive cubic
bound and the stated shape threshold give sign (-1) and margin
(m_3 b/6), where (m_3) is the literal cubic completion moment. -/
theorem newtonDet_signed {χ : Test} (hχ : Completion χ) {s c b K : ℝ}
    (hc : c ≤ s) (hSmall : s * completionMoment χ 5 ≤ completionMoment χ 3 / 2)
    (hb : 0 < b) (hK : |newtonDetCubic χ c b| ≤ K)
    (hRadius : b^2 * K ≤ completionMoment χ 3 / 6) :
    let G := rimNewtonCoreDet (newtonCentre χ c) (newtonCentreShape χ c) c b
    (1 : ℝ) * G = -|G| ∧ completionMoment χ 3 * b / 6 ≤ |G| := by
  dsimp only
  let m := completionMoment χ 3
  let G := rimNewtonCoreDet (newtonCentre χ c) (newtonCentreShape χ c) c b
  have hg : G ≤ - (m * b / 6) := by
    have hl := mul_le_mul_of_nonneg_left (newtonCentreShape_le hχ hc hSmall) (div_nonneg hb.le (by norm_num : (0:ℝ) ≤ 3))
    have hC := (le_abs_self (newtonDetCubic χ c b)).trans hK
    have hr := (mul_le_mul_of_nonneg_left hC (sq_nonneg b)).trans hRadius
    have h := mul_le_mul_of_nonneg_left hr hb.le
    dsimp [G,m]
    rw [newtonDet_factor]
    linarith only [hl,h]
  have hg₀ : G ≤ 0 := hg.trans (by dsimp [m]; linarith [mul_pos (completionMoment_pos hχ 3) hb])
  rw [abs_of_nonpos hg₀]
  exact ⟨by ring,by linarith only [hg]⟩

variable {κ : Constants} {x : Realized κ} {e : Canonical.Background x}
  {χ : Test} {H : Harmonics}

/-- The original prior's shape members lie between zero and its fixed
upper shape endpoint in the canonical max norm. -/
theorem priorShapeBounds {b : ℝ} (P : Prior e χ b H) {β : Param} (hβ : β ∈ P.box) :
    β.2 ∈ Icc 0 (P.center.2 + P.radius) := by
  have hh : ‖β - P.center‖ ≤ P.radius := by
    simpa only [Prior.box, Metric.mem_closedBall, dist_eq_norm] using hβ
  rw [Prod.norm_def, max_le_iff] at hh
  have hcoord : |β.2 - P.center.2| ≤ P.radius := by
    simpa only [Prod.snd_sub, Real.norm_eq_abs] using hh.2
  obtain ⟨hl,hr⟩ := abs_le.mp hcoord
  exact ⟨by linarith [P.positive.2.2],by linarith⟩

/-- The core interval, determinant sign and uniform Newton row bound
are selected before the strength and width of the prior. -/
theorem completionNewtonMargin_on_shapes (hχ : Completion χ) {s : ℝ}
    (hSmall : s * completionMoment χ 5 ≤ completionMoment χ 3 / 2) :
    ∃ δ > (0 : ℝ), (∀ r ∈ Ioo (-δ) δ, completionProfile χ r = 1) ∧
      ∀ {b : ℝ}, b ∈ Ioo 0 δ →
        0 < completionMoment χ 3 * b / 6 ∧
        ∃ M ≥ (0 : ℝ), ∀ a ∈ Icc (0 : ℝ) s,
          let G := rimNewtonCoreDet (newtonCentre χ a) (newtonCentreShape χ a) a b
          (1 : ℝ) * G = -|G| ∧ completionMoment χ 3 * b / 6 ≤ |G| ∧
          ‖rimNewtonValue (newtonCentre χ a) (newtonCentreShape χ a) a b‖ ≤ M ∧
          ‖rimNewtonRadial a b‖ ≤ M := by
  obtain ⟨R,hR,hCore⟩ := completionProfile_core hχ
  obtain ⟨K,hK,hCubic⟩ := newtonDetCubic_bound hχ s
  let m := completionMoment χ 3
  have hm : 0 < m := completionMoment_pos hχ 3
  let δ := min R (min 1 (m / (6*K)))
  have hδ : 0 < δ := lt_min hR (lt_min zero_lt_one (div_pos hm (by positivity)))
  refine ⟨δ,hδ,fun r hr => hCore r ⟨?_,?_⟩,?_⟩
  · exact (neg_le_neg (min_le_left R _)).trans_lt hr.1
  · exact hr.2.trans_le (min_le_left R _)
  intro b hb
  have hδ₁ : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ m / (6*K) := (min_le_right _ _).trans (min_le_right _ _)
  have hb₁ := hb.2.le.trans hδ₁
  have hRadius : b^2 * K ≤ m/6 := by
    have h := (le_div_iff₀ (by positivity : 0 < 6*K)).mp (hb.2.le.trans hδ₂)
    have hsq : b^2 ≤ b := by nlinarith [mul_nonneg hb.1.le (sub_nonneg.mpr hb₁)]
    exact (mul_le_mul_of_nonneg_right hsq hK.le).trans (by linarith only [h])
  let U (c : ℝ) := rimNewtonValue (newtonCentre χ c) (newtonCentreShape χ c) c b
  let W (c : ℝ) := rimNewtonRadial c b
  have ha := newtonCentre_continuous hχ
  have hac := newtonCentreShape_continuous χ
  have hCU : Continuous U := by unfold U rimNewtonValue; fun_prop
  have hCW : Continuous W := by unfold W rimNewtonRadial; fun_prop
  obtain ⟨MU,hMU⟩ := (isCompact_Icc (a := (0:ℝ)) (b := s)).exists_bound_of_continuousOn
    hCU.continuousOn
  obtain ⟨MW,hMW⟩ := (isCompact_Icc (a := (0:ℝ)) (b := s)).exists_bound_of_continuousOn
    hCW.continuousOn
  let M := max 0 (max MU MW)
  refine ⟨div_pos (mul_pos hm hb.1) (by norm_num), M, le_max_left _ _,
    fun a hsh => ?_⟩
  obtain ⟨hsign,hG⟩ := newtonDet_signed hχ hsh.2 hSmall hb.1
    (hCubic a hsh b ⟨hb.1.le,hb₁⟩) hRadius
  exact ⟨hsign,hG,(hMU a hsh).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hMW a hsh).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Choose the Newton margin for an original prior whose shape range is
contained in the selected compact interval. -/
theorem completionNewtonMargin (hχ : Completion χ) {s : ℝ}
    (hSmall : s * completionMoment χ 5 ≤ completionMoment χ 3 / 2) :
    ∃ δ > (0 : ℝ), (∀ r ∈ Ioo (-δ) δ, completionProfile χ r = 1) ∧
      ∀ {b : ℝ}, b ∈ Ioo 0 δ →
        0 < completionMoment χ 3 * b / 6 ∧
        ∃ M ≥ (0 : ℝ), ∀ (P : Prior e χ b H),
          P.center.2 + P.radius ≤ s → ∀ β ∈ P.box,
          let G := rimNewtonCoreDet (newtonCentre χ β.2) (newtonCentreShape χ β.2) β.2 b
          (1 : ℝ) * G = -|G| ∧ completionMoment χ 3 * b / 6 ≤ |G| ∧
          ‖rimNewtonValue (newtonCentre χ β.2) (newtonCentreShape χ β.2) β.2 b‖ ≤ M ∧
          ‖rimNewtonRadial β.2 b‖ ≤ M := by
  obtain ⟨δ,hδ,hCore,hMargin⟩ := completionNewtonMargin_on_shapes hχ hSmall
  refine ⟨δ,hδ,hCore,fun hb => ?_⟩
  obtain ⟨hg,M,hM,hNewton⟩ := hMargin hb
  refine ⟨hg,M,hM,fun P hP β hβ => ?_⟩
  have h := priorShapeBounds P hβ
  exact hNewton β.2 ⟨h.1,h.2.trans hP⟩

/-- On the prescribed completion the regular Bondi jet has a signed
determinant margin. Select the radius and Newton row bound before choosing
the weak strength. The estimates on the actual ADM jet remain explicit. -/
theorem completionSelectedRimJet (hχ : Completion χ) {s : ℝ}
    (hShape : s * completionMoment χ 5 ≤ completionMoment χ 3 / 2) :
    ∃ δ > (0 : ℝ), ∀ {b : ℝ}, b ∈ Ioo 0 δ →
      let g := completionMoment χ 3 * b / 6
      ∃ M ≥ (0 : ℝ), ∀ (P : Prior e χ b H), P.center.2 + P.radius ≤ s →
        ∀ (A : ∀ θ, PilotRadialADM (P.D θ)) (F : ∀ θ, PilotBondiFace (A θ)),
          ∀ {E : ℝ}, 0 ≤ E → P.center.1 + P.radius ≤ 1 →
          (let C := E + (1 + E) * E + 10 * E * M
           (4 * (16 * M) * C + 2 * C^2) * (P.center.1 + P.radius) ≤ 80 * g) →
          (∀ β ∈ P.box,
            let S := fun (θ p : Param) => (A θ).lightSpeed p + (A θ).shift p
            let q := (β,(0,b))
            let U := rimNewtonValue (newtonCentre χ β.2) (newtonCentreShape χ β.2) β.2 b
            let W := rimNewtonRadial β.2 b
            DifferentiableAt ℝ (fixedSensitivity S) q ∧ |S β q.2 - 1| ≤ E * β.1 ∧
            ∃ e₀ et er : Param, ‖e₀‖ ≤ E ∧ ‖et‖ ≤ E ∧ ‖er‖ ≤ E ∧
              fixedSensitivity S q = weightShape β.1 ((-10 : ℝ) • U + β.1 • e₀) ∧
              fixedSensitivityTime S q = weightShape β.1 ((6 : ℝ) • W + β.1 • et) ∧
              fixedSensitivityRadius S q = weightShape β.1 ((-10 : ℝ) • W + β.1 • er)) →
          ∀ β ∈ P.box,
            let v := fun (θ : Param) t r => (A θ).lightSpeed (t,r)
            let V := fun (θ : Param) t r => (A θ).shift (t,r)
            let S := fun (θ p : Param) => v θ p.1 p.2 + V θ p.1 p.2
            let R := fun θ => (F θ).radius
            let D := incomingSensitivity v V R
            let D' := incomingSensitivityTime S R
            HasDerivAt (D β) (D' β 0) 0 ∧
              80 * (P.center.1 - P.radius) * g ≤ rowDet (D β 0) (D' β 0) := by
  obtain ⟨δ,hδ,_,hMargin⟩ := completionNewtonMargin (e := e) (H := H) hχ hShape
  refine ⟨δ,hδ,fun {b} hb => ?_⟩
  obtain ⟨hg,M,hM,hNewton⟩ := hMargin hb
  refine ⟨M,hM,fun P hP A F E hE hUpper hSmall hJet => ?_⟩
  simpa only [one_mul] using
    selectedBondiRimJet P A F (newtonCentre χ) (newtonCentreShape χ)
      (by norm_num : |(1:ℝ)| = 1) hg hE hM hUpper hSmall (hNewton P hP) hJet

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
