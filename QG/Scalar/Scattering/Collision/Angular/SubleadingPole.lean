import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The parameter integral of a pair of scalar poles and its uniform subleading term. -/

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

/-- The scalar pole pair after Feynman parametrization. -/
noncomputable def subleadingPole (ε r : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (ε * (1 + ε) + u * (1 - u) * r)⁻¹

/-- Centering the Feynman parameter at one half gives the logarithmic evaluation. -/
theorem subleadingPole_eq {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    let s := Real.sqrt (1 + 4 * ε * (1 + ε) / r)
    subleadingPole ε r = (2 / (r * s)) * Real.log ((s + 1)^2 * r / (4 * ε * (1 + ε))) := by
  let s := Real.sqrt (1 + 4 * ε * (1 + ε) / r)
  have hs : 1 < s := by
    apply (Real.lt_sqrt zero_le_one).2
    have h : 0 < 4 * ε * (1 + ε) / r := by positivity
    linarith
  have hsPos : 0 < s := zero_lt_one.trans hs
  have hsSq : s^2 = 1 + 4 * ε * (1 + ε) / r := Real.sq_sqrt (by positivity)
  let G (u : ℝ) := ε * (1 + ε) + u * (1 - u) * r
  let F (u : ℝ) := (1 / (r * s)) * (Real.log (s + 2 * u - 1) - Real.log (s - 2 * u + 1))
  have hG (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : 0 < G u := by
    rw [uIcc_of_le zero_le_one] at hu
    have hProd := mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) hr.le
    exact add_pos_of_pos_of_nonneg (by positivity) hProd
  have hInt : IntervalIntegrable (fun u => (G u)⁻¹) volume 0 1 := by
    have hCont : Continuous G := by dsimp only [G]; fun_prop
    exact (hCont.continuousOn.inv₀ fun u hu => (hG u hu).ne').intervalIntegrable
  have hDeriv (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : HasDerivAt F (G u)⁻¹ u := by
    have hu' : u ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hu
    have hPlus : 0 < s + 2 * u - 1 := by linarith [hu'.1]
    have hMinus : 0 < s - 2 * u + 1 := by linarith [hu'.2]
    have hdPlus : HasDerivAt (fun t : ℝ => s + 2 * t - 1) 2 u := by
      simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).const_add s |>.sub_const 1
    have hdMinus : HasDerivAt (fun t : ℝ => s - 2 * t + 1) (-2) u := by
      simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).const_sub s |>.add_const 1
    have hProduct : (s + 2 * u - 1) * (s - 2 * u + 1) = (4 / r) * G u := by
      calc
        _ = s^2 - (2 * u - 1)^2 := by ring
        _ = _ := by
          rw [hsSq]
          dsimp only [G]
          field_simp [hr.ne']
          ring
    have hRat :
        (1 / (r * s)) * (2 / (s + 2 * u - 1) - (-2) / (s - 2 * u + 1)) =
          4 / (r * ((s + 2 * u - 1) * (s - 2 * u + 1))) := by
      field_simp [hr.ne', hsPos.ne', hPlus.ne', hMinus.ne']
      ring
    have h := ((hdPlus.log hPlus.ne').sub (hdMinus.log hMinus.ne')).const_mul (1 / (r * s))
    rw [hRat, hProduct] at h
    have hDenom : r * (4 / r * G u) = 4 * G u := by
      field_simp [hr.ne']
    have hCancel : 4 / (4 * G u) = (G u)⁻¹ := by
      field_simp [(hG u hu).ne']
    rw [hDenom, hCancel] at h
    exact h
  have hDen : (s - 1) * (s + 1) * r = 4 * ε * (1 + ε) := by
    calc
      _ = (s^2 - 1) * r := by ring
      _ = _ := by
        rw [hsSq]
        field_simp [hr.ne']
        ring
  have hRatio : (s + 1) / (s - 1) = (s + 1)^2 * r / (4 * ε * (1 + ε)) := by
    rw [← hDen]
    field_simp [sub_ne_zero.mpr hs.ne', show s + 1 ≠ 0 by positivity, hr.ne']
  change (∫ u in (0 : ℝ)..1, (G u)⁻¹) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
  calc
    F 1 - F 0 = (2 / (r * s)) * (Real.log (s + 1) - Real.log (s - 1)) := by
      simp only [F, mul_one, mul_zero, add_zero, sub_zero,
        show s + 2 - 1 = s + 1 by ring, show s - 2 + 1 = s - 1 by ring]
      ring
    _ = _ := by
      rw [← Real.log_div (show s + 1 ≠ 0 by positivity) (sub_ne_zero.mpr hs.ne'), hRatio]


-- The change to t = ε(1+ε)/r extracts the logarithmic singularity.
private noncomputable def subleadingPoleRemainder (t : ℝ) : ℝ :=
  let s := Real.sqrt (1 + 4 * t)
  (4 / (s * (s + 1))) * (t * Real.log t) + (2 / s) * Real.log ((s + 1) / 2)

private theorem subleadingPoleRemainder_tendsto :
    Tendsto subleadingPoleRemainder (𝓝 (0 : ℝ)) (𝓝 0) := by
  let s (t : ℝ) := Real.sqrt (1 + 4 * t)
  have hs : Continuous s := by dsimp only [s]; fun_prop
  have hs0 : s 0 = 1 := by simp [s]
  have hFirst : ContinuousAt (fun t => 4 / (s t * (s t + 1))) 0 :=
    continuousAt_const.div (hs.continuousAt.mul (hs.continuousAt.add continuousAt_const))
      (by simp [hs0])
  have hSecond : ContinuousAt (fun t => 2 / s t) 0 :=
    continuousAt_const.div hs.continuousAt (by simp [hs0])
  have hArg : ContinuousAt (fun t => (s t + 1) / 2) 0 :=
    (hs.continuousAt.add continuousAt_const).div_const _
  have hLog : ContinuousAt (fun t => Real.log ((s t + 1) / 2)) 0 := by
    have hOuter : ContinuousAt Real.log ((s 0 + 1) / 2) :=
      Real.continuousAt_log (by norm_num [hs0])
    exact hOuter.comp (f := fun t : ℝ => (s t + 1) / 2) hArg
  have hCont : ContinuousAt subleadingPoleRemainder 0 :=
    (hFirst.mul Real.continuous_mul_log.continuousAt).add (hSecond.mul hLog)
  have hZero : subleadingPoleRemainder 0 = 0 := by norm_num [subleadingPoleRemainder]
  simpa only [hZero] using hCont.tendsto

private theorem subleadingPole_sub_main {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    subleadingPole ε r - 2/r * (Real.log ((1+ε)/ε) + Real.log r) =
      2/r * (subleadingPoleRemainder (ε * (1+ε) / r) - 2 * Real.log (1+ε)) := by
  let t := ε * (1 + ε) / r
  let s := Real.sqrt (1 + 4 * t)
  let w := (s + 1) / 2
  have ht : 0 < t := by dsimp only [t]; positivity
  have hs : 0 < s := by dsimp only [s]; positivity
  have hs1 : 0 < s + 1 := by positivity
  have hw : 0 < w := by dsimp only [w]; positivity
  have hε1 : 0 < 1 + ε := by positivity
  have hsSq : s^2 = 1 + 4 * t := Real.sq_sqrt (by positivity)
  have hS : s = Real.sqrt (1 + 4 * ε * (1 + ε) / r) := by
    dsimp only [s, t]
    congr 1
    ring
  have hValue : subleadingPole ε r = (2 / (r * s)) * Real.log (w^2 / t) := by
    have h := subleadingPole_eq hε hr
    dsimp only at h
    rw [← hS] at h
    have hRatio : (s + 1)^2 * r / (4 * ε * (1 + ε)) = w^2 / t := by
      dsimp only [w, t]
      field_simp [hε.ne', hε1.ne', hr.ne']
      ring
    exact h.trans (by rw [hRatio])
  have hLog : Real.log ((1+ε)/ε) + Real.log r = -Real.log t + 2 * Real.log (1+ε) := by
    dsimp only [t]
    rw [Real.log_div hε1.ne' hε.ne', Real.log_div (mul_ne_zero hε.ne' hε1.ne') hr.ne',
      Real.log_mul hε.ne' hε1.ne']
    ring
  have hInv : 1 - 1/s = 4*t / (s*(s+1)) := by
    field_simp [hs.ne', hs1.ne']
    nlinarith only [hsSq]
  have hCoeff : (4 / (s * (s + 1))) * (t * Real.log t) = (1 - 1/s) * Real.log t := by
    rw [hInv]
    ring
  rw [hValue, hLog, Real.log_div (pow_ne_zero _ hw.ne') ht.ne', Real.log_pow]
  change 2 / (r*s) * (2 * Real.log w - Real.log t) -
    2 / r * (-Real.log t + 2 * Real.log (1+ε)) =
      2 / r * ((4 / (s*(s+1))) * (t * Real.log t) + (2/s) * Real.log w -
        2 * Real.log (1+ε))
  rw [hCoeff, div_mul_eq_div_div]
  ring

/-- The subleading logarithm is uniform on compact subsets of the open angular
interval. The compact set supplies a positive lower bound on the angle parameter. -/
theorem subleadingPole_uniform (K : Set ℝ) (hK : IsCompact K) (hk : K ⊆ Ioo 0 1) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ r ∈ K,
      |subleadingPole ε r - 2/r * (Real.log ((1+ε)/ε) + Real.log r)| < δ := by
  intro δ hδ
  by_cases hne : K.Nonempty
  · obtain ⟨r₀, hr₀, hMin⟩ := hK.exists_isMinOn hne continuous_id.continuousOn
    have hr₀Pos : 0 < r₀ := (hk hr₀).1
    let η := δ * r₀ / 4
    have hη : 0 < η := by dsimp only [η]; positivity
    have hNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), |subleadingPoleRemainder t| < η := by
      have h := subleadingPoleRemainder_tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp h η hη
    obtain ⟨ρ, hρ, hRem⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hNear
    have hParam : Continuous (fun ε : ℝ => ε * (1 + ε) / r₀) := by fun_prop
    have hParamLim : Tendsto (fun ε : ℝ => ε * (1 + ε) / r₀) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hParam.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hLog : ContinuousAt (fun ε : ℝ => 2 * Real.log (1 + ε)) 0 := by
      have hInner : Continuous (fun ε : ℝ => 1 + ε) := by fun_prop
      exact ((Real.continuousAt_log (show 1 + (0 : ℝ) ≠ 0 by norm_num)).comp
        hInner.continuousAt).const_mul 2
    have hLogLim : Tendsto (fun ε : ℝ => 2 * Real.log (1 + ε)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hLog.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hLogSmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |2 * Real.log (1+ε)| < η := by
      simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hLogLim η hη
    filter_upwards [eventually_mem_nhdsWithin, hParamLim.eventually_lt_const hρ, hLogSmall]
      with ε hε hSmall hLogBound
    intro r hr
    have hεPos : 0 < ε := hε
    have hrBound : r₀ ≤ r := hMin hr
    have hrPos : 0 < r := hr₀Pos.trans_le hrBound
    let t := ε * (1 + ε) / r
    have ht : t ∈ Ioo 0 ρ := by
      refine ⟨by dsimp only [t]; positivity, ?_⟩
      exact (div_le_div_of_nonneg_left (by positivity) hr₀Pos hrBound).trans_lt hSmall
    have hScale : 0 < 2/r := div_pos (by norm_num) hrPos
    rw [subleadingPole_sub_main hεPos hrPos, abs_mul, abs_of_pos hScale]
    calc
      _ ≤ (2/r) * (|subleadingPoleRemainder t| + |2 * Real.log (1+ε)|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) hScale.le
      _ < (2/r) * (η + η) := mul_lt_mul_of_pos_left (add_lt_add (hRem ht) hLogBound) hScale
      _ ≤ (2/r₀) * (η + η) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) hr₀Pos hrBound) (by positivity)
      _ = δ := by
        dsimp only [η]
        field_simp [hr₀Pos.ne']
        ring
  · exact Eventually.of_forall fun _ r hr => (hne ⟨r, hr⟩).elim

end QG.Scalar.Scattering
